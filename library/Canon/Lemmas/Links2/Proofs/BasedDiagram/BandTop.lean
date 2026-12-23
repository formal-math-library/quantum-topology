/-
The top generator of two waves in bands is the generator of top degree.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.RelativeGrading
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandModel
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.BandPairBigons
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Published2.TopDegree

/-!
# The top generator of two translates of a family of circles

In a band model three families of circles are graphs of small waves in bands around the same
circles.  Two of the families meet in two points in every band, the corners of two lenses.  Moving
the point of a generator from the first corner to the second along a lens has index one.  So the
choice of all first corners, the generator `FarFloer.Based.Isotopy.bandTop` of the proofs, is the
one common point of the two tori that has top degree in the official sense.

## Main result

* `Published2.Links.BasedDiagram.hasTopDegree_iff_eq_bandTop`
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy

namespace Published2.Links.BasedDiagram

section Pair

variable {D : FarFloer.Based.BasedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {R : FarFloer.Based.Isotopy.PairRealisation D}

/-- Moving the point in one band from the first corner of a lens to the second is a class of disks
of index one that avoids the basepoints. -/
theorem exists_class_update (h : FarFloer.Based.Isotopy.IsBandPair D G)
    (hR : ∀ c, (R.table.crossing c : D.Surface) = G c.1 (Isotopy.cornerAngle c.2, 0))
    {x : Fin D.d → Bool} {i : Fin D.d} (hi : x i = true) :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (R.generator x).1
        (R.generator (update x i false)).1,
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 := by
  classical
  have hpts : ∀ y : Fin D.d → Bool, (∀ k ≠ i, y k = x k) →
      SymmetricProductSpace.points (R.generator y).1 = G i (Isotopy.cornerAngle (y i), 0) ::ₘ
        ((Finset.univ : Finset (Fin D.d)).val.erase i).map (R.tuple x) := fun y hy => by
    change SymmetricProductSpace.points (SymmetricProductSpace.mk (R.tuple y)) = _
    rw [SymmetricProductSpace.points_mk, ← Fin.univ_val_map,
      ← Multiset.cons_erase (Finset.mem_univ_val i), Multiset.map_cons, Multiset.erase_cons_head]
    refine congrArg₂ _ (hR (i, y i)) (Multiset.map_congr rfl fun k hk => ?_)
    have hki : k ≠ i := ((Finset.univ : Finset (Fin D.d)).nodup.mem_erase_iff.1 hk).1
    simp only [FarFloer.Based.Isotopy.PairRealisation.tuple, hy k hki]
  have hx := hpts x fun _ _ => rfl
  have hy := hpts (update x i false) fun k hk => update_of_ne hk _ _
  rw [hi] at hx
  rw [update_self] at hy
  obtain ⟨φ, hφ, hμ⟩ := ((h.isLensWindow i).exists_class hx hy).1
  refine ⟨φ, (hφ.isWFree_iff D.w_notMem).2 fun m => indicator_of_notMem ?_ _, hμ⟩
  rintro ⟨p, hp, hpm⟩
  exact h.bands.notMem i p ((abs_snd_lt_of_mem_lensModel hp).trans (by norm_num)) ⟨m, hpm.symm⟩

/-- From the choice of all first corners there is to every other generator a class of disks that
avoids the basepoints and whose index is the number of second corners. -/
theorem exists_class_card (h : FarFloer.Based.Isotopy.IsBandPair D G)
    (hR : ∀ c, (R.table.crossing c : D.Surface) = G c.1 (Isotopy.cornerAngle c.2, 0))
    (s : Finset (Fin D.d)) :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (R.generator fun _ => true).1 (R.generator fun k => decide (k ∉ s)).1,
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun k : Fin D.d => decide (k ∉ (∅ : Finset (Fin D.d)))) = fun _ => true from
      funext fun k => by simp]
    exact ⟨(WhitneyPath.classEquiv (R.generator _).2 (R.generator _).2).symm
      (Path.Homotopic.Quotient.refl _), (isWFree_iff D.w_notMem).2
        (FarFloer.Based.BasedDiagram.isClassMultiplicity_refl _),
      MaslovSplice.maslovIndex_refl D.isCurveFamily_lower D.isCurveFamily_upper D.crosses _⟩
  | insert i s hi ih =>
    obtain ⟨φ, hφ, hμ⟩ := ih
    obtain ⟨ψ, hψ, hν⟩ := exists_class_update h hR (x := fun k => decide (k ∉ s)) (i := i)
      (by simpa using hi)
    have e : update (fun k => decide (k ∉ s)) i false = fun k => decide (k ∉ insert i s) := by
      funext k
      by_cases hk : k = i <;> simp [hk]
    rw [← e, Finset.card_insert_of_notMem hi]
    exact ⟨juxtapose φ ψ, ((isWFree_juxtapose_iff D.w_notMem (R.generator _).2 (R.generator _).2
      (R.generator _).2 φ ψ).1 hφ).2 hψ, (isMaslovIndex_juxtapose D.isCurveFamily_lower
        D.isCurveFamily_upper D.crosses (R.generator _).2 (R.generator _).2 (R.generator _).2
        hμ hν _).2 (by push_cast; rfl)⟩

/-- The index of a class that avoids the basepoints is the number of bands in which it leaves the
first corner less the number of those in which it arrives there. -/
theorem index_eq_of_isWFree {x y : Fin D.d → Bool}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (R.generator x).1 (R.generator y).1} {μ : ℤ}
    (hw : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) : μ = ∑ i, choiceDiff x y i := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have heq := R.table.eqOn_spread (fun z hz q hq => hf.eq_of_mem_connectedComponentIn
    (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2) hz hq)
    (forall_mem_range.2 ((hf.isWFree_iff D.w_notMem).1 hw))
  have hfu : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ
      (R.table.spread fun n => regionValue f (R.table.region n)) := fun p hp n => by
    rw [← heq hp]
    exact hf p hp n
  rw [R.index_eq hfu hμ]
  exact Finset.sum_congr rfl fun i _ => (R.hasCorners_spread_iff _ x y).1
    (hfu.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses) i

end Pair

/-- **The top generator of two waves is the generator of top degree**, and there is no other. -/
theorem hasTopDegree_iff_eq_bandTop {D : FarFloer.Based.BasedDiagram} {z Q : Set D.Surface}
    {G : Fin D.d → ℝ × ℝ → D.Surface} {v : Fin 3 → ℝ × ℝ}
    (h : FarFloer.Based.Isotopy.IsBandModel D z Q G v) {l l' : Fin 3} (hl : l ≠ l')
    (θ : SymmetricProductSpace D.Surface D.d) :
    HasTopDegree (range ∘ bandCurve G (v l)) (range ∘ bandCurve G (v l')) D.w θ ↔
      θ = (FarFloer.Based.Isotopy.bandTop h l l').1 := by
  set E := (FarFloer.Based.Isotopy.bandQuadruple h).pair l.succ l'.succ
    ((Fin.succ_injective 3).ne hl)
  obtain ⟨G', hG', htop⟩ := FarFloer.Based.Isotopy.exists_isBandPair_wave (D := E) (G := G)
    ⟨h.bands.isBand, h.bands.eq_of_apply_eq, fun i p hp hw => h.bands.notMem i p hp
      (Or.inl (Or.inl hw))⟩ (h.small l) (h.small l') (h.wave_ne hl) (fun _ => rfl) fun _ => rfl
  obtain ⟨R, hR⟩ := hG'.exists_pairRealisation
  have hθ : (R.generator fun _ => true).1 = (FarFloer.Based.Isotopy.bandTop h l l').1 :=
    congrArg SymmetricProductSpace.mk (funext fun k => (hR (k, true)).1.trans (htop k))
  rw [← hθ]
  refine ⟨fun ⟨hm, hall⟩ => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := R.bijective_generator.surjective ⟨θ, hm⟩
    obtain rfl : (R.generator x).1 = θ := congrArg Subtype.val hx
    obtain ⟨φ, μ, hw, hμ, h0⟩ := hall _ (R.generator fun _ => true).2
    have hs := index_eq_of_isWFree (D := E) (R := R) hw hμ
    have hnp : ∀ i ∈ Finset.univ, choiceDiff x (fun _ => true) i ≤ 0 := fun i _ => by
      cases hy : x i <;> simp [choiceDiff, hy]
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos hnp).1 (le_antisymm (Finset.sum_nonpos hnp)
      (hs ▸ h0))
    refine congrArg (fun x => (R.generator x).1) (funext fun i => ?_)
    have := h1 i (Finset.mem_univ i)
    cases hy : x i <;> simp [choiceDiff, hy] at this ⊢
  · rintro rfl
    refine ⟨(R.generator _).2, fun y hy => ?_⟩
    obtain ⟨b, hb⟩ := R.bijective_generator.surjective ⟨y, hy⟩
    obtain rfl : (R.generator b).1 = y := congrArg Subtype.val hb
    obtain ⟨s, rfl⟩ : ∃ s : Finset (Fin E.d), b = fun k => decide (k ∉ s) :=
      ⟨Finset.univ.filter fun k => b k = false, funext fun k => by simp⟩
    obtain ⟨φ, hφ, hμ⟩ := exists_class_card hG' (fun c => (hR c).1) s
    exact ⟨φ, _, hφ, hμ, Int.natCast_nonneg _⟩

end Published2.Links.BasedDiagram
