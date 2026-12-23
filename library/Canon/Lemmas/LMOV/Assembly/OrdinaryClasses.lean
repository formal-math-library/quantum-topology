/-
Decorated bundles with some classes carrying any decorations, reduced to configurations.
-/
import Canon.Lemmas.LMOV.Assembly.BundledMoments
import Canon.Lemmas.LMOV.Configuration.Ordinary
import Canon.Lemmas.LMOV.Configuration.Refinement

/-!
# Classes with any decorations

An element of the algebra on the strands of a bundle is a combination of words on single strands,
so a class with any decoration is a combination of ordinary classes of configurations, and a bound
on the cumulants of configurations with an ordinary class passes to these decorated bundles.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Bundled.exists_splitDeco`: a decoration as a combination of words.
* `LMOV.Configuration.Bundled.dvd_cumulant_of_khat`: the bound for decorated bundles.
-/

noncomputable section

namespace LMOV.Configuration.Bundled

open Congruence Cable Cumulant HeckeAlgebraB

variable {R : Type*} [CommRing R] {P : Setting R}

/-- The decoration of a class is a combination of the decorations of refinements whose marked
classes keep `deco` and whose other classes are words on single strands. -/
theorem exists_splitDeco {b : ℕ} (mk : Bool) (x : Hk P.s b)
    (hx : mk = true → b = P.n ∧ x = slot _ _ b 0 P.deco) :
    ∃ L : List (R × List (ℕ × Bool)),
      (∀ ru ∈ L, IsWordOn (if mk = true then 1 else b) ru.2) ∧
      ∀ (γ : ℕ) (y : Hk P.s γ), (mk = true → γ = P.n ∧ HEq y P.deco) →
        (mk = false → γ = 1 ∧ y = 1) →
        x = ∑ j : Fin L.length, L[j.1].1 • (slot _ _ b 0 y *
          (crossHom P.s b (wordBraid b L[j.1].2 fun _ => γ) : Hk P.s b)) := by
  cases mk with
  | true =>
    refine ⟨[(1, [])], fun ru h => ?_, fun γ y hy _ => ?_⟩
    · obtain rfl := List.mem_singleton.1 h
      exact isWordOn_nil _
    · obtain ⟨rfl, hy⟩ := hy rfl
      obtain rfl := eq_of_heq hy
      simp [wordBraid, (hx rfl).2]
  | false =>
    obtain ⟨L, hL, hsum⟩ := exists_wordsElt_eq P.s x
    refine ⟨L, fun ru h => ?_, fun γ y _ hy => ?_⟩
    · simpa using hL ru h
    · obtain ⟨rfl, rfl⟩ := hy rfl
      simp only [slot_one_eq, one_mul]
      rw [← hsum, wordsElt, ← List.sum_ofFn, ← List.ofFn_getElem_eq_map]
      rfl

/-- **A bound on configurations with an ordinary class passes to decorated bundles whose classes
outside `mk` carry any decorations.** -/
theorem dvd_cumulant_of_khat (hw : IsUnit P.weight)
    (ind : ∀ (C : Config) (N : ℕ), C.IsValid → C.strands P.n C.classes ≤ N →
      (∃ c ∈ C.classes, C.marked c = false) →
      skeinE P.s P.n ^ (2 * C.markedCount C.classes) ∣ C.khat P N C.classes)
    {B : Bundled} (hB : B.IsValid) {N : ℕ} (hN : B.strands B.classes ≤ N) (mk : ℕ → Bool)
    (hsz : ∀ c ∈ B.classes, mk c = false → 0 < B.size c) (D : ∀ c, Hk P.s (B.size c))
    (hmk : ∀ c ∈ B.classes, mk c = true → B.size c = P.n ∧ D c = slot _ _ (B.size c) 0 P.deco)
    (hord : ∃ c ∈ B.classes, mk c = false) :
    skeinE P.s P.n ^ (2 * (B.classes.filter fun c => mk c = true).card) ∣
      cumulant (B.value P.s P.circle P.param N D) B.classes := by
  classical
  let C₀ : Config := ⟨B.k, B.word, B.lab, mk⟩
  let g : ℕ → ℕ := fun c => if mk c = true then P.n else 1
  let m : ℕ → ℕ := fun c => if mk c = true then 1 else B.size c
  let D' : ∀ c, Hk P.s (g c) := C₀.bundledDeco P
  have hg : ∀ c, (mk c = true → g c = P.n ∧ HEq (D' c) P.deco) ∧
      (mk c = false → g c = 1 ∧ D' c = 1) := fun c => by
    refine ⟨fun h => ⟨if_pos h, ?_⟩, fun h => ⟨if_neg (by simp [h]), ?_⟩⟩
    · simp only [D', Config.bundledDeco]
      rw [dif_pos (show C₀.marked c = true from h)]
      exact cast_heq _ _
    · simp only [D', Config.bundledDeco]
      rw [dif_neg (show ¬C₀.marked c = true by simp [C₀, h])]
      rfl
  have hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c := fun c hc => by
    by_cases h : mk c = true
    · simp [m, g, h, (hmk c hc h).1]
    · simp [m, g, h, hsz c hc (by simpa using h)]
  have hsplit : ∀ c, ∃ L : List (R × List (ℕ × Bool)), c ∈ B.classes →
      (∀ ru ∈ L, IsWordOn (m c) ru.2) ∧ D c = ∑ j : Fin L.length, L[j.1].1 •
        (slot _ _ (B.size c) 0 (D' c) * (crossHom P.s (B.size c)
          (wordBraid (B.size c) L[j.1].2 fun _ => g c) : Hk P.s (B.size c))) := fun c => by
    by_cases hc : c ∈ B.classes
    · obtain ⟨L, hL, h⟩ := exists_splitDeco (mk c) (D c) (hmk c hc)
      exact ⟨L, fun _ => ⟨hL, h (g c) (D' c) (hg c).1 (hg c).2⟩⟩
    · exact ⟨[], fun h => absurd h hc⟩
  choose L hL using hsplit
  let E : ∀ c, Fin (L c).length → Hk P.s (B.size c) := fun c j =>
    slot _ _ (B.size c) 0 (D' c) *
      (crossHom P.s (B.size c) (wordBraid (B.size c) (L c)[j.1].2 fun _ => g c) : Hk P.s (B.size c))
  let Dφ : (∀ c : B.classes, Fin (L c).length) → ∀ c, Hk P.s (B.size c) := fun φ c =>
    if h : c ∈ B.classes then E c (φ ⟨c, h⟩) else 0
  rw [(isMultilinearMoments_value P.s P.circle P.param hB hN).cumulant_sum subset_rfl
    (κ := fun c => Fin (L c).length) (fun c j => (L c)[j.1].1) E D (fun c => (hL c c.2).2) Dφ
    fun φ c => dif_pos c.2]
  refine Finset.dvd_sum fun φ _ => Dvd.dvd.mul_left ?_ _
  let u : ℕ → List (ℕ × Bool) := fun c =>
    if h : c ∈ B.classes then (L c)[(φ ⟨c, h⟩).1].2 else []
  have hu : ∀ c ∈ B.classes, IsWordOn (m c) (u c) := fun c hc => by
    simp only [u, dif_pos hc]
    exact (hL c hc).1 _ (List.getElem_mem _)
  let C : Config := ⟨(B.refine m g u).k, (B.refine m g u).word, (B.refine m g u).lab, mk⟩
  have hcl : C.classes = B.classes := classes_refine (g := g) (u := u) hm
  have hC : C.IsValid :=
    { isWordOn := isWordOn_refine (g := g) hB hu
      lab_perm := lab_perm_refine (g := g) hB hu
      sameCycle := fun p hp q hq e hmp => sameCycle_refine (g := g) hB hu (c := C.lab p)
        (fun j hj => by
          have h1 : m (C.lab p) = 1 := if_pos hmp
          obtain rfl : j = 0 := by omega
          exact Equiv.Perm.SameCycle.refl _ _) p hp q hq rfl e.symm }
  have hCN : C.strands P.n C.classes ≤ N := by
    rw [hcl]
    exact (strands_refine (g := g) (u := u) hm B.classes).trans_le hN
  have hval : cumulant (B.value P.s P.circle P.param N (Dφ φ)) B.classes =
      cumulant ((C.toBundled P.n).value P.s P.circle P.param N (C.bundledDeco P)) B.classes := by
    refine cumulant_congr fun S hS _ => ?_
    refine value_refine P.s P.circle P.param hB hm hu ((B.strands_mono hS).trans hN)
      fun c hc _ => ?_
    simp only [Dφ, E, u, dif_pos hc]
    rfl
  have h := ind C N hC hCN (by rw [hcl]; exact hord)
  rw [C.khat_eq_mul_cumulant P subset_rfl, IsUnit.dvd_mul_left] at h
  · rw [hval]
    rw [hcl] at h
    simpa [Config.markedCount, hcl, C] using h
  · refine IsUnit.prod_iff.2 fun c _ => ?_
    unfold Config.classWeight
    split_ifs
    exacts [hw.pow _, isUnit_one]

end LMOV.Configuration.Bundled
