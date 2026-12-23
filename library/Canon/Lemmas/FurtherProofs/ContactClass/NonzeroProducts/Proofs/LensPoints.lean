/-
Lemmas only: discs without the basepoint, weighted by a point in a lens.
-/
import Canon.Lemmas.FurtherTheory.RibbonMaps.Proofs.PointDiscs
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.SURG.Plus.LensOperators

/-!
# Points in lenses

Let the regions of a pair of families without the basepoint be lenses in pairs, counted oddly.  A
point in one of the lenses of a band weighs the discs without the basepoint: they change the upper
corner of this band to the lower one, and nothing else.

## Main results

* `FurtherProofs.ContactClass.loopDiscs_zero_eq_ite`: the discs.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
open FurtherTheory.RibbonMaps (loopDiscs pointDiscs weightDiscs valueModTwo valueModTwo_eq)
open FloerAnalysis.Degeneration (Disc existsUnique_mult)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {B : PointedDiagram} {ι C : Type*} [Fintype ι]
  {T : RegionTable (range ∘ B.lower) (range ∘ B.upper) (range B.w) (ι × Bool) C} {e : ι × Bool → C}

open scoped Classical in
/-- **A point in a lens weighs the changes of its band**: among the discs of multiplicity zero at
the basepoint those over the point are counted oddly when they change the upper corner of the band
to the lower one, and there are no others. -/
theorem loopDiscs_zero_eq_ite (hinj : Injective e)
    (he : ∀ c j, T.quarter (e c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hne : ∀ c ∉ range e, ∀ j, T.quarter c j = none) (hk : B.k = 1)
    (hchoice : ∀ x : B.Generator, IsBandChoice T e x.1) (A : AnalyticData B)
    {J : ℝ → ∀ x : SymmetricProductSpace B.Surface B.d,
      TangentSpace 𝓘(ℝ, Fin B.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin B.d → ℂ) x} (hJ : A.IsPath J)
    (hodd : ∀ (y x : B.Generator) i s, IsFlip T e y.1 x.1 i →
      Odd (Nat.card {t : Disc B.lower B.upper J y x //
        IsDomain (range ∘ B.lower) (range ∘ B.upper) t.1.1 (T.spread (Pi.single (i, s) 1))}))
    (m : Fin B.k) {i : ι} {s : Bool} {q : B.Surface} (hq : q ∈ T.region (i, s))
    (y x : B.Generator) :
    loopDiscs B.lower B.upper (B.w m) (fun _ : Unit => q) J y x 0 =
      if IsFlip T e y.1 x.1 i then 1 else 0 := by
  have : Subsingleton (Fin B.k) := by rw [hk]; infer_instance
  have hz := B.w_notMem m
  have hqo := RegionTable.mem_offCurves (T.region_mem (i, s)) hq
  set P := fun t : Disc B.lower B.upper J y x =>
    IsDomain (range ∘ B.lower) (range ∘ B.upper) t.1.1 (T.spread (Pi.single (i, s) 1))
  have hval : ∀ t : DiscLevels.LevelDisc B.lower B.upper (B.w m) J y x 0,
      valueModTwo (IsClassMultiplicity (range ∘ B.lower) (range ∘ B.upper) q t.1.1.1) =
        (if P t.1 then 1 else 0) ∧ (P t.1 → IsFlip T e y.1 x.1 i) := fun ⟨t, ht⟩ => by
    obtain ⟨f, hf⟩ := exists_isDomain t.1.1
    have h0 : f (B.w m) = 0 := ((hf _ hz 0).1 ht).symm
    obtain ⟨u, hu, -⟩ := t.2.2
    obtain ⟨i', s', heq, hflip⟩ := exists_single_of_index_one hinj he hne hk hchoice t.1.2 hf
      (by rintro _ ⟨m', rfl⟩; rw [Subsingleton.elim m' m, h0]) (fun p hp =>
        GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu hp ((hf p hp _).2 rfl)) rfl
    have hfq : f q = (Pi.single (i', s') 1 : ι × Bool → ℤ) (i, s) :=
      (heq hqo).trans (T.spread_apply _ hq)
    have hP : P t ↔ (i, s) = (i', s') := by
      refine ⟨fun h => ?_, fun h p hp n => by rw [h]; exact heq hp ▸ hf p hp n⟩
      have h1 := (hf q hqo _).1 ((h q hqo _).2 rfl)
      rw [T.spread_apply _ hq, Pi.single_eq_same, hfq] at h1
      by_contra hn
      rw [Pi.single_eq_of_ne hn] at h1
      exact one_ne_zero h1
    refine ⟨?_, fun h => (show i = i' from congrArg Prod.fst (hP.1 h)) ▸ hflip⟩
    rw [valueModTwo_eq (existsUnique_mult _ hqo) ((hf q hqo _).2 rfl), hfq, Pi.single_apply]
    simp only [hP]
    split_ifs <;> simp
  have hsum : loopDiscs B.lower B.upper (B.w m) (fun _ : Unit => q) J y x 0 =
      ∑ᶠ t : DiscLevels.LevelDisc B.lower B.upper (B.w m) J y x 0, if P t.1 then 1 else 0 :=
    (Fintype.sum_unique _).trans (finsum_congr fun t => (hval t).1)
  rw [hsum]
  split_ifs with hflip
  · have hcard : {t : DiscLevels.LevelDisc B.lower B.upper (B.w m) J y x 0 | P t.1}.ncard =
        Nat.card {t // P t} := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_congr
        { toFun := fun t => ⟨t.1.1, t.2⟩
          invFun := fun t => ⟨⟨t.1, (t.2 _ hz 0).2 (T.spread_eq_zero _ (mem_range_self m)
            (mem_connectedComponentIn hz)).symm⟩, t.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have ho := hodd y x i s hflip
    rw [← hcard] at ho
    have hfin := Set.finite_of_ncard_ne_zero ho.pos.ne'
    have hone : ∀ t ∈ hfin.toFinset, (if P t.1 then (1 : ZMod 2) else 0) = 1 := fun t ht =>
      if_pos (hfin.mem_toFinset.1 ht)
    rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun t ht => by
        by_contra hn
        exact ht (if_neg fun h => hn (hfin.mem_toFinset.2 h)),
      Finset.sum_congr rfl hone, Finset.sum_const, ← ncard_eq_toFinset_card _ hfin, nsmul_one]
    exact ZMod.natCast_eq_one_iff_odd.2 ho
  · exact finsum_eq_zero_of_forall_eq_zero fun t => if_neg fun h => hflip ((hval t).2 h)

end FurtherProofs.ContactClass

end
