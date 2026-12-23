/-
Lemmas only: the signed count of each lens is a unit near the complex structure.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.LensSums
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.LensCounts

/-!
# The signs of lenses

In a table of lenses whose other regions see no domain that avoids the basepoint, every lens from
a tuple to its flip is a bigon without a flat domain below it.  Near the complex structure it thus
has one disc, with a unit as sign at regular paths for every system of orientations.  A turn at a
point of one lens in each band, chosen in each sector, makes the two lenses to each flip of every
tuple of upper crossings cancel, so the tops are cycles with signs (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Section 9.1, with
signs).

## Main results

* `FloerTheory.SignedRectangles.eventually_isUnit_lensSign`: units at every lens.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Isotopy
open FloerAnalysis.Degeneration (Cls Disc)
open FloerAnalysis.Isotopy.LensTable (IsBandChoice IsFlip)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.SignedRectangles

variable {D : PointedDiagram} {W : Set D.Surface} {ι C : Type*} [Fintype ι]
  {T : RegionTable (range ∘ D.lower) (range ∘ D.upper) W (ι × Bool) C} {e : ι × Bool → C}

variable (hinj : Injective e)
  (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
  (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none)
  (hk : D.k = 1) (hW : range D.w ⊆ W)
  (hchoice : ∀ x : D.Generator, IsBandChoice T e x.1)

include hinj he hne hk hW hchoice in
open scoped Classical in
/-- Each lens from a tuple to its flip is the domain of a class of index one. -/
theorem exists_lens_class (hd : 2 ≤ D.d) {y x : D.Generator} {i : ι} (s : Bool)
    (hflip : IsFlip T e y.1 x.1 i) :
    ∃ φ : Cls D.lower D.upper y x,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (T.spread (Pi.single (i, s) 1)) ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      ∀ m, T.spread (Pi.single (i, s) 1) (D.w m) = 0 := by
  obtain ⟨φ, hφ⟩ := D.exists_isDomain_of_hasCorners hd y x
    (fun p hp q hq => T.spread_constant _ p hp q hq)
    (LensTable.hasCorners_spread_single hinj he hne s hflip)
  have hzero : ∀ p ∈ W, T.spread (Pi.single (i, s) 1) p = 0 := fun p hp => by
    rw [RegionTable.spread, dif_neg]
    rintro ⟨n, hn⟩
    exact disjoint_left.1 (T.disjoint_marked n) hn hp
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex (D := D) (x := y) (y := x) φ
  obtain rfl : μ = 1 := by
    have h := LensTable.maslovIndex_eq_lowerCount (n := 0) hinj he hne hk (hchoice y) (hchoice x) hμ
      hφ hzero
    rw [hflip.lowerCount_eq hinj] at h
    push_cast at h
    linarith
  exact ⟨φ, hφ, hμ, fun m => hzero _ (hW (mem_range_self m))⟩

variable
  (hflat : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y) f,
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f → (∀ m, f (D.w m) = 0) → ∀ p ∈ W, f p = 0)

include hinj he hne hk hW hchoice hflat in
open scoped Classical in
/-- **Every lens has one disc** near the complex structure at regular paths, and counts a unit for
every system of orientations. -/
theorem eventually_isUnit_lensSign [Fact (1 ≤ (3 : ℝ≥0∞))] (hd : Nonempty ι → 2 ≤ D.d)
    (hclosed : ∀ n, Nonempty (closure (T.region n) ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (A : AnalyticData D) (R : Type*) [CommRing R] :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      D.IsMinusRegular 3 K → ∀ (y x : D.Generator) (i : ι) (s : Bool), IsFlip T e y.1 x.1 i →
        Nat.card {t : Disc D.lower D.upper K y x //
          IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 (T.spread (Pi.single (i, s) 1))} = 1 ∧
        ∀ 𝒥, (∀ P, A.IsPath P → P ∈ 𝒥) →
        ∀ o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
          IsUnit (lensSign T (fun a b (t : Disc D.lower D.upper K a b) =>
            (o.diskSign (x := a) (y := b) K t.1.1 t.2.1 : R)) y x (i, s)) := by
  have hflat' : Cells.HasNoFlatDomains D := fun x y φ f μ hf hw hpos hμ hμ0 => by
    obtain ⟨ν, hν, -⟩ := TR.existsUnique_isMaslovIndex (D := D) (x := x) (y := y) φ
    obtain rfl : ν = μ := by exact_mod_cast (D.maslovIndex_eq_measures x y hν hf).trans hμ.symm
    have h0 := LensTable.eq_zero_of_index_nonpos hinj he hne hk hchoice hν hf
      (hflat x y φ f hf hw) hpos hμ0
    exact ⟨h0, Cells.eq_of_dartValue_eq_zero hf (funext fun a =>
      h0 _ ((Cells.cellPair D).cornerPoint_mem_off a))⟩
  have := D.finite_generator
  have hev : ∀ y x : D.Generator, ∀ i : ι, ∀ s : Bool,
      ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
        𝓝[{K | A.IsPath K}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
        D.IsMinusRegular 3 K → IsFlip T e y.1 x.1 i →
          Nat.card {t : Disc D.lower D.upper K y x //
            IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1
              (T.spread (Pi.single (i, s) 1))} = 1 ∧
          ∀ 𝒥, (∀ P, A.IsPath P → P ∈ 𝒥) →
          ∀ o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
            IsUnit (lensSign T (fun a b (t : Disc D.lower D.upper K a b) =>
              (o.diskSign (x := a) (y := b) K t.1.1 t.2.1 : R)) y x (i, s)) := fun y x i s => by
    by_cases hflip : IsFlip T e y.1 x.1 i
    swap
    · exact Eventually.of_forall fun _ _ h => absurd h hflip
    obtain ⟨φ, hφ, hμ, hfw⟩ := exists_lens_class hinj he hne hk hW hchoice (hd ⟨i⟩) s hflip
    filter_upwards [FarFloer.SuturedNotTaut.eventually_ncard_eq_one_of_below A hφ hfw hμ
        (fun x y ψ f μ hf hw hpos _ => hflat' x y ψ f μ hf hw hpos)
        (Or.inl (LensTable.isPolygonDomain_single hinj he hne hchoice hclosed hφ)),
      eventually_mem_nhdsWithin] with K hone hK hreg _
    obtain ⟨O₀, hO₀⟩ := Set.ncard_eq_one.1 hone
    obtain ⟨ψ₀, hψ₀, hmem⟩ := mem_iUnion₂.1 (hO₀.ge (mem_singleton O₀))
    have hind : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ₀ 1 := by
      obtain ⟨ν, hν, -⟩ := TR.existsUnique_isMaslovIndex (D := D) (x := y) (y := x) ψ₀
      obtain rfl : ν = 1 := (D.isMaslovIndex_eq_of_eqOn hμ hν hφ hψ₀ fun _ _ => rfl).symm
      exact hν
    have : Unique ({t : Disc D.lower D.upper K y x //
        IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1 (T.spread (Pi.single (i, s) 1))} :
        Type _) := ⟨⟨⟨⟨ψ₀, hind⟩, O₀, hmem⟩, hψ₀⟩, by
      rintro ⟨⟨⟨ψ, hψμ⟩, O, hO⟩, hψ⟩
      obtain rfl : O = O₀ := hO₀.le (mem_iUnion₂.2 ⟨ψ, hψ, hO⟩)
      obtain rfl : ψ = ψ₀ := eq_of_mem_unparametrizedModuli hO hmem
      rfl⟩
    refine ⟨Nat.card_unique, fun 𝒥 h𝒥 o => ?_⟩
    unfold lensSign
    rw [finsum_unique]
    refine (Int.isUnit_iff.2 ?_).map (Int.castRingHom R)
    exact FarFloer.Signs.diskSign_eq_one_or_of_isRegularDisc A (by norm_num)
      ENNReal.ofNat_ne_top h𝒥 o hK this.default.1.1.2
      (fun u hu => hreg _ _ _ u hu <| by
        obtain ⟨z, z', hz⟩ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
          D.isCurveFamily_upper D.crosses y.2 this.default.1.1.2 one_ne_zero hu.2.choose
          hu.2.choose_spec.1
        by_contra! hne'
        exact hz (by rw [hne' z, hne' z'])) this.default.1.2.2
  filter_upwards [eventually_all.2 fun y => eventually_all.2 fun x => eventually_all.2 fun i =>
    eventually_all.2 (hev y x i)] with K hK hreg y x i s hflip
  exact hK y x i s hreg hflip

end FloerTheory.SignedRectangles
