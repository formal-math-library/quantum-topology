/-
Lemmas only: the groups of the graded parts of a diagram of the knot of a link.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.ShiftedGroups

/-!
# The groups of a graded part

A diagram of the knot of a link may have generators in several `Spin^c` structures.  A set of
generators that no class of disks leaves, with gradings and with free groups without marks, has the
groups of a grid diagram of the link, up to a shift of the gradings.  The shift is that of the
greatest degrees for the two basepoints.

## Main results

* `FurtherNotions.KnotFloer.holdsForGenericPath_exists_shift_part`: the groups of a graded part.
-/

open Set Finsupp HeegaardFloer FloerAnalysis FurtherNotions.LinkKnotFloer ComparisonTheorems.HatHomology
open FarFloer.Signs (toBasedData toBasedDiagram)
open FarFloer.Based (NearlySymmetricData)
open _root_.Grid (Diagram SignAssignment)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.KnotFloer

/-- A function with finitely many values other than zero, and with one, has no period. -/
theorem eq_zero_of_periodic {r : ℤ × ℤ → ℕ} (hr : r.support.Finite) {b : ℤ × ℤ} (hb : r b ≠ 0)
    {s : ℤ × ℤ} (h : ∀ b, r (b + s) = r b) : s = 0 := by
  by_contra hs
  refine infinite_of_injective_forall_mem (s := r.support) (f := fun k : ℕ => b + k • s)
    (fun k l hkl => ?_) (fun k => ?_) hr
  · have := smul_left_injective ℤ hs (a₁ := (k : ℤ)) (a₂ := l) (by simpa using hkl)
    exact_mod_cast this
  · induction k with
    | zero => simpa using hb
    | succ k ih =>
      change r (b + (k + 1) • s) ≠ 0
      rw [succ_nsmul, ← add_assoc, h]
      exact ih

variable {m n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {D : AnalyticDiagram o} {z : D.Surface}

/-- A graded part with all generators is that of its gradings. -/
theorem exists_eq_gradedPart (hd : 0 < D.genus + 1 - 1)
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (N : GradedPart (toBasedDiagram (AnalyticBridge.pointed D hd)) {z}) (hN : N.gens = univ) :
    ∃ h, N = gradedPart hd hz (M := N.maslov) (A := N.alexander) h := by
  have hw := (AnalyticBridge.pointed D hd).w_notMem (0 : Fin 1)
  have hsum : ∀ f : D.Surface → ℤ, ∑ i, f ((AnalyticBridge.pointed D hd).w i) = f D.basepoint :=
    fun f => Fin.sum_univ_one fun _ => f D.basepoint
  refine ⟨⟨fun x y φ μ n hμ hn => ?_, fun x y φ k n hk hn => ?_⟩, ?_⟩
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    have h := (N.sub_eq (x := x) (y := y) (hN.ge (mem_univ x)) hμ hf).1
    rwa [hsum, ← show n = f D.basepoint from (hf _ hw n).1 hn] at h
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex (D := AnalyticBridge.pointed D hd) φ
    have h := (N.sub_eq (x := x) (y := y) (hN.ge (mem_univ x)) hμ hf).2
    rwa [hsum, Finset.sum_singleton, ← show k = f D.basepoint from (hf _ hw k).1 hk,
      ← (hf _ hz n).1 hn] at h
  · obtain ⟨g, M, A, h₁, h₂⟩ := N
    obtain rfl : g = univ := hN
    rfl

/-- **The groups of a graded part.**  On an admissible diagram of the knot of a link, for a generic
path, let the groups of a graded part without marks be free, and let `t` and `t'` be the greatest
degrees of its homology modulo two for the two basepoints.  Then `t - t'` is even, and the groups of
the part are those of a grid diagram of the link, with the gradings raised by `t` and by half of
`t - t'`. -/
theorem holdsForGenericPath_exists_shift_part {G : Diagram n} (hG : G.Presents L)
    (S : SignAssignment n) (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) (hd : 0 < D.genus + 1 - 1)
    (hA : D.IsAdmissible)
    (hD : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) (or : D.Orientations) :
    D.HoldsForGenericPath fun J =>
      ∀ N : GradedPart (toBasedDiagram (AnalyticBridge.pointed D hd)) {z},
      (∀ e, Module.Free ℤ (N.group (A := toBasedData (AnalyticBridge.data D hd)) or J univ e)) →
      ∀ t t' : ℤ, IsGreatest {e | Nontrivial (supportedHomology (hatAt D J D.basepoint)
          (N.gens ∩ {x | N.maslov x = e}) (N.gens ∩ {x | N.maslov x = e + 1}))} t →
        IsGreatest {e | Nontrivial (supportedHomology (hatAt D J z)
          (N.gens ∩ {x | N.maslov x - 2 * N.alexander x = e})
          (N.gens ∩ {x | N.maslov x - 2 * N.alexander x = e + 1}))} t' →
      ∃ k, t - t' = 2 * k ∧ ∀ e i, Nonempty (N.group
        (A := toBasedData (AnalyticBridge.data D hd)) or J {i + k} (e + t) ≃ₗ[ℤ]
          hatGroup G S u (e, i)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  -- a diagram on which all generators are joined
  obtain ⟨F, hdF, y, M₁, A₁, -, hF, hFA, h₁, -⟩ := exists_free_bigraded hK
  have hA' := AnalyticBridge.isAdmissible_pointed D hd hA
  have hFA' := AnalyticBridge.isAdmissible_pointed F hdF hFA
  obtain ⟨hFF, e⟩ := isFiltered_and_arePartners_of_isKnotification hK rfl
    (AnalyticBridge.isKnotDiagramOf_pointed F hdF hF) hFA' rfl
    (AnalyticBridge.isKnotDiagramOf_pointed D hd hD) hA'
  have hDF := isFiltered_pointed hd hD hK hA'
  have hz := mem_offCurves_of_isKnotDiagram hD
  have hy := mem_offCurves_of_isKnotDiagram hF
  obtain ⟨o₁, ho₁⟩ := exists_haveSameGroups_of_hasPartners h₁ hFF hDF e.1
    (AnalyticBridge.data F hdF) (A := AnalyticBridge.data D hd) or hp hp'
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticBridge.holdsForGenericPath_and_data hd
    (holdsForGenericPath_rank_neg hK hD hd hA) (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (FurtherNotions.SuturedPaths.holdsForGenericPath_isHatRegular (hatData D hd) hp hp'))) ?_
  rintro J ⟨hneg, hr, hJ⟩ N hfree t t' ht ht'
  obtain ⟨N₀, hN₀, -, hsame⟩ := ho₁ J hJ hr N (Or.inl ⟨t, by
    rw [hatDifferential_pointed]
    exact ht.1⟩)
  obtain ⟨J₁, ⟨hgroups, hneg₁⟩, hsame, hr₁, hJ₁⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticBridge.holdsForGenericPath_and_data hdF (AnalyticDiagram.holdsForGenericPath_and
      (holdsForGenericPath_exists_shift hG S u hK hdF hFA hF o₁)
      (holdsForGenericPath_rank_neg hK hF hdF hFA)) (NearlySymmetricData.HoldsForGenericPath.and
        hsame (NearlySymmetricData.HoldsForGenericPath.and_isPath
          (FurtherNotions.SuturedPaths.holdsForGenericPath_isHatRegular (hatData F hdF) hp hp'))))
  have : Finite F.Generator := AnalyticBridge.finite_generator F
  obtain ⟨e₁, e₂⟩ := GradedPart.nonempty_equiv_modTwo (A := AnalyticBridge.data D hd)
    (A' := AnalyticBridge.data F hdF) hA' hp hp' or hJ hr
    (fun p hp => Finset.mem_singleton.1 hp ▸ hz) hFA' hJ₁ hr₁
    (fun p hp => Finset.mem_singleton.1 hp ▸ hy) hsame
  rw [hatDifferential_pointed, hatDifferential_pointed] at e₁
  have hrank : ∀ b, N.rank J b = N₀.rank J₁ b := fun b => (e₂ b).some.finrank_eq
  obtain ⟨hMA, hN₀'⟩ := exists_eq_gradedPart hdF hy N₀ hN₀
  have hdeg : ∀ x, ∀ y ∈ (hatAt F J₁ F.basepoint (single x 1)).support,
      N₀.maslov y = N₀.maslov x - 1 := fun x y' h => by
    rw [← hatDifferential_pointed hdF] at h
    exact (N₀.maslov_of_mem_support (A := AnalyticBridge.data F hdF) hFA' hp hp' o₁ hJ₁ hr₁
      (fun p hp => Finset.mem_singleton.1 hp ▸ hy) (hN₀.ge (mem_univ x)) h).2
  -- gradings counted from the top
  let M : F.Generator → ℤ := fun x => N₀.maslov x - t
  have hMA' : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ F.lower)
      (range ∘ F.upper) F.basepoint y M N₀.alexander :=
    ⟨fun x y φ μ k hμ hk => (sub_sub_sub_cancel_right _ _ _).trans (hMA.1 x y φ μ k hμ hk), hMA.2⟩
  have hw : ∀ e, e ∈ classDegrees (hatAt F J₁ F.basepoint) M ↔
      Nontrivial (supportedHomology (hatAt D J D.basepoint) (N.gens ∩ {x | N.maslov x = e + t})
        (N.gens ∩ {x | N.maslov x = e + t + 1})) := fun e => by
    have hset : ∀ k k', k + t = k' → N₀.gens ∩ {x | N₀.maslov x = k'} = {x | M x = k} :=
      fun k k' hk => by
        rw [hN₀, univ_inter]
        exact Set.ext fun x => by simp only [M, mem_ofPred_eq]; omega
    rw [mem_classDegrees_iff (M := M) fun x y' h => by simp only [M]; have := hdeg x y' h; omega,
      ← hset e (e + t) rfl, ← hset (e + 1) (e + t + 1) (by ring)]
    exact (e₁ (e + t)).some.symm.toEquiv.nontrivial_congr
  have htop : IsLinkHatHomology.HasTopDegreeZero (hatAt F J₁ F.basepoint) M :=
    ⟨(hw 0).2 (by rw [zero_add]; exact ht.1), fun e he => by
      have := ht.2 ((hw e).1 he)
      omega⟩
  have hf : Module.Free ℤ (F.integralHomology o₁ J₁ .hat univ) :=
    (free_and_finrank_integralHomology hdF hFA hp hp' o₁ hJ₁ hr₁
      (fun p hp => Finset.mem_singleton.1 hp ▸ hy) N₀ hN₀ fun e => by
        have := hfree e
        exact .of_equiv (hsame univ ordConnected_univ e).some).1
  obtain ⟨c, hc, hsecond⟩ := hgroups hf M N₀.alexander hMA' htop
  -- the ranks have one symmetry, so the degrees for the second basepoints agree
  obtain ⟨b₀, hb₀⟩ := exists_levelRank_ne_zero hdF hFA hp hp' o₁ hJ₁ hr₁ hy hMA hf
    (htop.1.imp fun _ h => h.2)
  have hrank₁ : N₀.rank J₁ = levelRank (hatAt F J₁ F.basepoint) N₀.maslov N₀.alexander :=
    funext fun b => by
      rw [← hatDifferential_pointed hdF]
      exact N₀.rank_eq_levelRank hN₀ b
  rw [← hrank₁] at hb₀
  obtain ⟨-, s, hs, hN⟩ := hneg N b₀ ((hrank b₀).trans_ne hb₀)
  obtain ⟨hdeg', s₁, hs₁, hN₁⟩ := hneg₁ N₀ b₀ hb₀
  obtain rfl : s = s₁ := sub_eq_zero.1 (eq_zero_of_periodic (r := N₀.rank J₁)
    (hrank₁ ▸ finite_support_levelRank) hb₀ fun b => by
      have h := (hs (b - s₁)).symm.trans ((hrank _).trans (hs₁ (b - s₁)))
      rwa [hrank, sub_add_cancel, show b - s₁ + s = b + (s - s₁) by abel] at h)
  have hz' : ∀ e, e ∈ classDegrees (hatAt F J₁ y) (fun x => M x - 2 * N₀.alexander x) ↔
      Nontrivial (supportedHomology (hatAt D J z)
        (N.gens ∩ {x | N.maslov x - 2 * N.alexander x = e + t})
        (N.gens ∩ {x | N.maslov x - 2 * N.alexander x = e + t + 1})) := fun e => by
    have hset : ∀ k k', k + t = k' → N₀.gens ∩ {x | N₀.maslov x - 2 * N₀.alexander x = k'} =
        {x | M x - 2 * N₀.alexander x = k} := fun k k' hk => by
      rw [hN₀, univ_inter]
      exact Set.ext fun x => by simp only [M, mem_ofPred_eq]; omega
    rw [mem_classDegrees_iff (M := fun x => M x - 2 * N₀.alexander x) fun x y' h => by
        simp only [M]
        have := hdeg' x (hN₀.ge (mem_univ x)) y' h
        omega,
      ← hset e (e + t) rfl, ← hset (e + 1) (e + t + 1) (by ring), hN₁, hN]
    exact (e₁ (e + t + s.1)).some.symm.toEquiv.nontrivial_congr
  have htt := ht'.unique (b := 2 * c + t) ⟨(hz' _).1 hsecond.1, fun e he => by
    have := hsecond.2 ((hz' (e - t)).2 (by rwa [sub_add_cancel]))
    omega⟩
  refine ⟨-c, by omega, fun e i => ?_⟩
  obtain ⟨f⟩ := hsame {i + -c} ordConnected_singleton (e + t)
  obtain ⟨f'⟩ := hc e (i + -c)
  have hpiece := nonempty_group_linearEquiv_piece hdF hy hMA o₁ hJ₁ (e + t) (i + -c)
  have hset : ∀ k k', k + t = k' → {x | N₀.maslov x = k' ∧ N₀.alexander x = i + -c} =
      {x | M x = k ∧ N₀.alexander x = i + -c} := fun k k' hk =>
    Set.ext fun x => by simp only [M, mem_ofPred_eq]; omega
  rw [← hN₀'] at hpiece
  change Nonempty (_ ≃ₗ[ℤ] supportedHomology _ {x | N₀.maslov x = e + t ∧ N₀.alexander x = i + -c}
    {x | N₀.maslov x = e + t + 1 ∧ N₀.alexander x = i + -c}) at hpiece
  rw [hset e (e + t) rfl, hset (e + 1) (e + t + 1) (by ring)] at hpiece
  rw [neg_add_cancel_right] at f'
  exact ⟨f.trans (hpiece.some.trans f')⟩

end FurtherNotions.KnotFloer

end
