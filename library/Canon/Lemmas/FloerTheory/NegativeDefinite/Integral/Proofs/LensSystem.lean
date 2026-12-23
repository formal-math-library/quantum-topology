/-
Lemmas only: a system of orientations for which a top of a table of lenses is a signed cycle.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.NiceCounts
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.FloerAnalysis.Flavours.SignedPairCounts
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.LensCounts

/-!
# A signed cycle in a table of lenses

Let the regions off the basepoint be lenses in pairs and let no class of index one from a
generator have positive multiplicity at the basepoint.  Then near the complex structure each disc
of index one from it has the domain of one lens, and each lens has at most one.  Where these
discs are even in number and their signs are units, a twist at a point of one lens in every band
makes the signs of the two cancel.  There are only finitely many such twists, so systems for all
of them can be fixed before the paths (Ozsváth and Szabó, Proposition 9.4).

## Main results

* `FloerTheory.NegativeDefinite.sum_lensSigns_eq_zero`: two opposite units.
* `FloerTheory.NegativeDefinite.exists_isDomain_lens`,
  `FloerTheory.NegativeDefinite.exists_lensDiscs`: the lenses of the discs.
* `FloerTheory.NegativeDefinite.exists_twist_weightCount_lenses`: the twist.
-/

open Set Filter Topology Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy
  FloerAnalysis.Degeneration FarFloer
open LensTable (IsBandChoice IsFlip)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- Units at evenly many places, at most one on each of two sides, cancel when one side is turned
by the opposite of their product. -/
theorem sum_lensSigns_eq_zero {L : Type*} [Fintype L] (heven : Even (Fintype.card L))
    (s : L → Bool) (hs : Injective s) (u : L → ℤ) (hu : ∀ a, IsUnit (u a)) (c : ℤ)
    (hc : ∀ a b, s a = true → s b = false → c = -(u a * u b)) :
    ∑ a, (if s a then c else 1) * u a = 0 := by
  classical
  have hle := Fintype.card_le_of_injective s hs
  rw [Fintype.card_bool] at hle
  obtain ⟨k, hk⟩ := heven
  obtain h0 | h2 : Fintype.card L = 0 ∨ Fintype.card L = 2 := by omega
  · have : IsEmpty L := Fintype.card_eq_zero_iff.1 h0
    exact Finset.sum_of_isEmpty _
  have hbij : Bijective s := (Fintype.bijective_iff_injective_and_card s).2 ⟨hs, by simp [h2]⟩
  obtain ⟨a, ha⟩ := hbij.2 true
  obtain ⟨b, hb⟩ := hbij.2 false
  rw [Finset.sum_eq_add a b (fun h => by simp [h, hb] at ha)
    (fun x _ hx => by
      rcases Bool.eq_false_or_eq_true (s x) with h | h
      · exact absurd (hs (h.trans ha.symm)) hx.1
      · exact absurd (hs (h.trans hb.symm)) hx.2)
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
  rw [if_pos ha, hb, if_neg Bool.false_ne_true, hc a b ha hb]
  rcases Int.isUnit_iff.1 (hu a) with h | h <;> rcases Int.isUnit_iff.1 (hu b) with h' | h' <;>
    simp [h, h']

variable {D : PointedDiagram} {ι C : Type*} [Fintype ι]
  {T : RegionTable (range ∘ D.lower) (range ∘ D.upper) (range D.w) (ι × Bool) C} {e : ι × Bool → C}

/-- **Discs in lenses.**  Each disc of index one without the basepoint from a generator has the
domain of one lens of a band. -/
theorem exists_isDomain_lens [DecidableEq ι] (hinj : Injective e)
    (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none) (hk : D.k = 1)
    (hchoice : ∀ x : D.Generator, IsBandChoice T e x.1) (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {θ y : D.Generator} {m : Fin D.k}
    (d : DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0) :
    ∃ c : ι × Bool, IsFlip T e θ.1 y.1 c.1 ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) d.1.1.1 (T.spread (Pi.single c 1)) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨f, hf⟩ := exists_isDomain d.1.1.1
  have hfw : ∀ q ∈ range D.w, f q = 0 := by
    rintro _ ⟨m', rfl⟩
    obtain rfl := Subsingleton.elim m' m
    exact ((hf _ (D.w_notMem m') 0).1 d.2).symm
  obtain ⟨i, s, heq, hflip⟩ := LensTable.exists_single_of_index_one hinj he hne hk hchoice
    d.1.1.2 hf hfw (fun q hq => by
      obtain ⟨v, hv, -⟩ := id d.1.2.2
      exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hv hq ((hf q hq _).2 rfl))
      rfl
  exact ⟨(i, s), hflip, fun q hq n => by
    rw [show T.spread (Pi.single (i, s) 1) q = f q by convert (heq hq).symm]
    exact hf q hq n⟩

omit [Fintype ι] in
/-- Two tuples differ by the flip of at most one band. -/
theorem eq_of_isFlip (hinj : Injective e) {x y : SymmetricProductSpace D.Surface D.d} {i i' : ι}
    (h : IsFlip T e x y i) (h' : IsFlip T e x y i') : i = i' := by
  by_contra hne
  have h₁ := h (e (i, true))
  have h₂ := h' (e (i, true))
  simp [hinj.eq_iff, hne] at h₁ h₂
  omega

/-- **Discs in lenses.**  Near the complex structure each disc of index one without the basepoint
from a generator has the domain of one lens of a band, and each lens has at most one. -/
theorem exists_lensDiscs [DecidableEq ι] (hinj : Injective e)
    (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none) (hk : D.k = 1)
    (hchoice : ∀ x : D.Generator, IsBandChoice T e x.1) (A : AnalyticData D) (θ : D.Generator)
    (m : Fin D.k) :
    ∃ V ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∀ J ∈ V, A.IsPath J → ∀ y : D.Generator,
        ∃ c : DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0 → ι × Bool,
          (Injective fun d => (c d).2) ∧ ∀ d, IsFlip T e θ.1 y.1 (c d).1 ∧
            IsDomain (range ∘ D.lower) (range ∘ D.upper) d.1.1.1
              (T.spread (Pi.single (c d) 1)) := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hnice : IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
    LensTable.isNiceDiagram hinj he hne
  obtain ⟨V, hV, hVW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (Based.eventually_hasPolygonCounts (D := Signs.toBasedDiagram D) (Signs.toBasedData A) hnice)
  refine ⟨V, hV, fun J hJV hJp y => ?_⟩
  have hcount : Based.HasPolygonCounts (Signs.toBasedDiagram D) J := hVW ⟨hJV, hJp⟩
  have hnonneg : ∀ (d : Disc D.lower D.upper J θ y) {f : D.Surface → ℤ},
      IsDomain (range ∘ D.lower) (range ∘ D.upper) d.1.1 f →
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q := fun d f hf q hq => by
    obtain ⟨v, hv, -⟩ := id d.2.2
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJp hv hq ((hf q hq _).2 rfl)
  choose c hcflip hcdom using
    exists_isDomain_lens hinj he hne hk hchoice A hJp (θ := θ) (y := y) (m := m)
  refine ⟨c, fun d d' hdd => ?_, fun d => ⟨hcflip d, hcdom d⟩⟩
  have hcc : c d = c d' := Prod.ext (eq_of_isFlip hinj (hcflip d) (hcflip d')) hdd
  have hf := hcdom d
  have hw : ∀ m', T.spread (Pi.single (c d) 1) (D.w m') = 0 := fun m' =>
    T.spread_eq_zero _ (mem_range_self m') (mem_connectedComponentIn (D.w_notMem m'))
  have hpoly := Based.Cells.isEmptyPolygon_of_index_one (D := Signs.toBasedDiagram D) hnice
    hf hw (hnonneg d.1 hf) (D.maslovIndex_eq_measures _ _ d.1.1.2 hf) rfl
  obtain ⟨o, ho⟩ := ncard_eq_one.1 ((hcount θ y d.1.1.1
    ((hf.isWFree_iff D.w_notMem).2 hw) d.1.1.2).1 _ hf hpoly)
  have h₁ : d.1.2.1 = o := ho.le (mem_iUnion₂.2 ⟨_, hf, d.1.2.2⟩)
  have h₂ : d'.1.2.1 = o := ho.le (mem_iUnion₂.2 ⟨_, hcc ▸ hcdom d', d'.1.2.2⟩)
  obtain ⟨⟨⟨φ, hφ⟩, ⟨O, hO⟩⟩, hdn⟩ := d
  obtain ⟨⟨⟨φ', hφ'⟩, ⟨O', hO'⟩⟩, hdn'⟩ := d'
  dsimp only at h₁ h₂
  obtain rfl : O = O' := h₁.trans h₂.symm
  obtain rfl : φ = φ' := eq_of_mem_unparametrizedModuli hO hO'
  rfl

open scoped Classical in
/-- **A top of a table of lenses is a signed cycle of every multiplicity** for a twist of any
system at one point in each band, at paths with generic properties near the complex structure at
which it is a cycle modulo two. -/
theorem exists_twist_weightCount_lenses (hinj : Injective e)
    (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none) (hk : D.k = 1)
    (hchoice : ∀ x : D.Generator, IsBandChoice T e x.1) (A : AnalyticData D) (θ : D.Generator)
    (m : Fin D.k)
    (htop : ∀ (y : D.Generator) (φ : Cls D.lower D.upper θ y) (n : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n → n ≤ 0)
    (o₀ : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    {p : ι → D.Surface} (hp : ∀ i, p i ∈ T.region (i, true)) :
    ∃ V ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∀ J ∈ V, A.IsPath J →
        (∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 → ∀ O ∈ Orbits D.lower D.upper J φ,
            IsUnit (o₀.diskSign (x := x) (y := y) J φ O)) →
        (∀ (y : D.Generator) (n : ℤ), DiscLevels.count D.lower D.upper (D.w m) J θ y n = 0) →
        ∃ t : ι → ℤˣ, ∀ o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)),
          (∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y) (f : D.Surface → ℤ),
            IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
              Orientation.HasSignRatio o₀ o φ (∏ i, t i ^ (f (p i) - f (D.w m)))) →
          ∀ (y : D.Generator) (n : ℤ),
            DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
              (fun x y (d : Disc D.lower D.upper J x y) =>
                o.diskSign (x := x) (y := y) J d.1.1 d.2.1) (D.w m) θ y n = 0 := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨V, hV, hVJ⟩ := exists_lensDiscs hinj he hne hk hchoice A θ m
  refine ⟨V, hV, fun J hJV hJp hsign hcyc => ?_⟩
  choose c hcinj hc using hVJ J hJV hJp
  have hFp : ∀ c i, T.spread (Pi.single c 1) (p i) = if c = (i, true) then 1 else 0 := fun c i => by
    simp only [T.spread_apply _ (hp i), Pi.single_apply, eq_comm]
  have hFz : ∀ c, T.spread (Pi.single c 1) (D.w m) = 0 := fun c =>
    T.spread_eq_zero _ (mem_range_self m) (mem_connectedComponentIn (D.w_notMem m))
  have hlevel : ∀ {y : D.Generator} (d : Disc D.lower D.upper J θ y) {n : ℤ},
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) d.1.1 n → n = 0 :=
    fun d n hn => by
    obtain ⟨v, hv, -⟩ := id d.2.2
    exact le_antisymm (htop _ _ n d.1.2 hn)
      (GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJp hv (D.w_notMem m) hn)
  have hfin : ∀ y : D.Generator, Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0) :=
    fun y => Finite.of_injective _ (hcinj y)
  have hu : ∀ {y : D.Generator} (d : DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0),
      IsUnit (o₀.diskSign (x := θ) (y := y) J d.1.1.1 d.1.2.1) := fun d =>
    hsign _ _ _ d.1.1.2 _ d.1.2.2
  -- the twist
  let sgn : (Σ y : D.Generator, DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0) → ℤˣ :=
    fun d => (hu d.2).unit
  let t : ι → ℤˣ := fun i =>
    if h : ∃ a b : Σ y : D.Generator, DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0,
        c _ a.2 = (i, true) ∧ c _ b.2 = (i, false) then
      -(sgn h.choose * sgn h.choose_spec.choose)
    else 1
  refine ⟨t, fun o ho y n => ?_⟩
  by_cases hn : n = 0
  swap
  · have : IsEmpty (DiscLevels.Counted (fun _ _ t : _ => t.1.1) (D.w m) θ y n
        (A := Disc D.lower D.upper J)) := ⟨fun d => hn (hlevel d.1 d.2)⟩
    exact finsum_of_isEmpty _
  subst hn
  have := hfin y
  have := Fintype.ofFinite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0)
  have heven : Even (Fintype.card (DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0)) := by
    have h := hcyc y 0
    rwa [DiscLevels.levelCount_eq_natCard D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      (D.w_notMem m) le_rfl (hfin y), Nat.card_eq_fintype_card, ZMod.natCast_eq_zero_iff_even] at h
  refine Eq.trans (finsum_eq_sum_of_fintype
    (α := DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0) _) ?_
  rcases isEmpty_or_nonempty (DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0) with hE | ⟨⟨d₀⟩⟩
  · exact Finset.sum_of_isEmpty _
  set i := (c y d₀).1
  have hi : ∀ d : DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0, c y d = (i, (c y d).2) :=
    fun d => Prod.ext (eq_of_isFlip hinj (hc y d).1 (hc y d₀).1) rfl
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_)
    (sum_lensSigns_eq_zero heven (fun d => (c y d).2) (hcinj y)
      (fun d => o₀.diskSign (x := θ) (y := y) J d.1.1.1 d.1.2.1) (fun d => hu d) (t i : ℤ) ?_)
  · dsimp only
    rw [Signs.diskSign_eq_mul_of_hasSignRatio (ho _ _ _ _ (hc y d).2) J d.1.2.1,
      hi d, Finset.prod_eq_single i (fun j _ hj => by simp [hFp, hFz, Ne.symm hj])
      fun h => absurd (Finset.mem_univ i) h]
    cases (c y d).2 <;> simp [hFp, hFz]
  intro a b ha hb
  have hex : ∃ a b : Σ y : D.Generator, DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0,
      c _ a.2 = (i, true) ∧ c _ b.2 = (i, false) :=
    ⟨⟨y, a⟩, ⟨y, b⟩, (hi a).trans (by rw [ha]), (hi b).trans (by rw [hb])⟩
  -- the flip in a band is one generator
  have hsame : ∀ (d : Σ y : D.Generator, DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0)
      (d' : DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0), c _ d.2 = c y d' →
        d = ⟨y, d'⟩ := by
    rintro ⟨y', d⟩ d' hdd
    obtain rfl : y' = y := Subtype.ext (LensTable.eq_of_points_eq
      ((hc y' d).1.points_eq (hdd ▸ (hc y d').1) (hchoice y').1 (hchoice y).1))
    exact congrArg _ (hcinj y' (congrArg Prod.snd hdd))
  have e₁ := congrArg sgn (hsame hex.choose a
    (hex.choose_spec.choose_spec.1.trans ((hi a).trans (by rw [ha])).symm))
  have e₂ := congrArg sgn (hsame hex.choose_spec.choose b
    (hex.choose_spec.choose_spec.2.trans ((hi b).trans (by rw [hb])).symm))
  rw [show t i = -(sgn hex.choose * sgn hex.choose_spec.choose) from dif_pos hex, e₁, e₂]
  simp [sgn]

end FloerTheory.NegativeDefinite

end
