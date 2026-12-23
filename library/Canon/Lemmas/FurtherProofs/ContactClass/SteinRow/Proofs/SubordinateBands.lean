/-
Lemmas only: the normal form of two systems of circles in subordinate position.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopCycles
import Canon.Lemmas.FloerAnalysis.SURG.TriangleUpperLenses
import Canon.Lemmas.HeegaardFloer.Reversal.ReflectedTriple
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.LensSqueeze
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TopBands

/-!
# The normal form of a pair in subordinate position

Let two systems of circles with one basepoint be in subordinate position with one meridian, and let
some generator have torsion.  Then one circle of the first system crosses its partner once, and
every other one has a band, disjoint from the other bands, the meridian and the basepoint, in which
it is the core and its partner the wave.

## Main definitions

* `FurtherProofs.ContactClass.IsOnceCrossed B σ l em H`: the normal form.

## Main results

* `FurtherProofs.ContactClass.hasSubordinatePosition_symm`: the position is symmetric.
* `FurtherProofs.ContactClass.exists_isOnceCrossed`: the normal form exists.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis FloerAnalysis.Isotopy
  FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.ContactClass

/-- **The subordinate position is symmetric.** -/
theorem hasSubordinatePosition_symm {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {b c : Fin d → Circle → S} {z : S} {n : ℕ}
    (hb : ∀ i, Injective (b i)) (hc : ∀ i, Continuous (c i) ∧ Injective (c i))
    (h : HasSubordinatePosition b c z n) : HasSubordinatePosition c b z n := by
  -- the reflected families are in this position, and it is a topological condition
  have hT := (toConj S).injective
  have hrange : ∀ (g : Fin d → Circle → S) i,
      range (Reflection.conjFamily g i) = toConj S '' range (g i) := fun g i => range_comp _ _
  obtain ⟨σ, L, hL, hdis, hone, htwo⟩ := Reflection.hasSubordinatePosition_reflect hb hc h
  simp only [hrange, disjoint_image_iff hT, ← image_inter hT, ncard_image_of_injective _ hT]
    at hdis hone htwo
  refine ⟨σ, L, hL, hdis, hone, fun i hi => ⟨(htwo i hi).1, ?_⟩⟩
  obtain ⟨-, F, hF, hF0, hinj, hr, havoid⟩ := htwo i hi
  refine ⟨fun p => (toConj S).symm (F p), (toConj S).symm.continuous.comp hF, fun u => ?_,
    (toConj S).symm.injective.comp hinj, ?_, fun p hp => havoid p ?_⟩
  · change (toConj S).symm (F (0, u)) = _
    rw [hF0]
    rfl
  · rw [show (fun u => (toConj S).symm (F (1, u))) = (toConj S).symm ∘ fun u => F (1, u) from rfl,
      range_comp, hr, ← image_comp]
    simp
  · rw [← image_empty (toConj S), Reflection.otherCircles_conjFamily,
      Reflection.otherCircles_conjFamily, ← image_union, ← image_insert_eq]
    exact ⟨_, hp, (toConj S).apply_symm_apply _⟩

/-- The circle `l` of the first system crosses its partner once, and the others `em k` are in
disjoint positive bands `H k` the cores, with their partners as waves. -/
structure IsOnceCrossed (B : PointedDiagram) {n : ℕ} (σ : Equiv.Perm (Fin B.d)) (l : Fin B.d)
    (em : Fin n → Fin B.d) (H : Fin n → ℝ × ℝ → B.Surface) : Prop where
  /-- A circle meets no circle but its partner. -/
  disjoint : ∀ i j, j ≠ σ i → Disjoint (range (B.lower i)) (range (B.upper j))
  /-- The meridian crosses its partner once. -/
  once : (range (B.lower l) ∩ range (B.upper (σ l))).ncard = 1
  /-- The bands are numbered without repetitions. -/
  injective : Injective em
  /-- They are those of the circles other than the meridian. -/
  exists_iff : ∀ i, (∃ k, em k = i) ↔ i ≠ l
  /-- The bands are disjoint and avoid the basepoint, the meridian and its partner. -/
  bands : IsBandFamily (range B.w ∪ (range (B.lower l) ∪ range (B.upper (σ l)))) H
  /-- They are positively oriented. -/
  positive : ∀ k, IsPositiveAt (H k) 0
  /-- The circles of the first system are the cores. -/
  core : ∀ k, range (B.lower (em k)) = range fun u => H k (u, 0)
  /-- Their partners are the waves. -/
  wave : ∀ k, range (B.upper (σ (em k))) = range fun u => H k (u, lensHeight u)

/-- **The normal form at a generator with torsion.** -/
theorem exists_isOnceCrossed {B : PointedDiagram} (hk : B.k = 1) (m : Fin B.k)
    (hs : HasSubordinatePosition B.lower B.upper (B.w m) 1) {θ : B.Generator}
    (ht : IsTorsionAt B θ) :
    ∃ (n : ℕ) (σ : Equiv.Perm (Fin B.d)) (l : Fin B.d) (em : Fin n → Fin B.d)
      (H : Fin n → ℝ × ℝ → B.Surface), IsOnceCrossed B σ l em H := by
  classical
  obtain ⟨σ, L, hL, hne, hone, hband⟩ :=
    DInvariant.FloerTheory.AbsoluteGrading.exists_bands_of_isTorsionAt hk m hs ht
  obtain ⟨l, rfl⟩ := Finset.card_eq_one.1 hL
  set e := Fintype.equivFin {i : Fin B.d // i ≠ l}
  set em : Fin (Fintype.card {i : Fin B.d // i ≠ l}) → Fin B.d := fun k => (e.symm k).1
  have hem : Injective em := Subtype.val_injective.comp e.symm.injective
  have hneq : ∀ k, em k ≠ l := fun k => (e.symm k).2
  choose G hG hGoff hcore hwave using fun k => hband (em k) (by simpa using hneq k)
  have hlow : ∀ k i (p : ℝ × ℝ), |p.2| < 1 → G k p ∈ range (B.lower i) → i = em k :=
    fun k i p hp h => by_contra fun hne' => hGoff k p hp
      (Or.inr (Or.inl (Or.inr (mem_biUnion (show i ∈ {j | j ≠ em k} from hne') h))))
  have hup : ∀ k i (p : ℝ × ℝ), |p.2| < 1 → G k p ∈ range (B.upper i) → i = σ (em k) :=
    fun k i p hp h => by_contra fun hne' => hGoff k p hp
      (Or.inr (Or.inr (Or.inr (mem_biUnion (show i ∈ {j | j ≠ σ (em k)} from hne') h))))
  have h1 : ∀ s, |lensHeight s| < 1 := fun s => (abs_lensHeight_lt s).trans (by norm_num)
  have hA : ∀ k (p : ℝ × ℝ), |p.2| < 1 → (G k p ∈ ⋃ i, range (B.lower i) ↔ p.2 = 0) := by
    refine fun k p hp => ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨em k, ?_⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain rfl := hlow k i p hp hi
      rw [hcore] at hi
      obtain ⟨s, hs'⟩ := hi
      exact ((hG k).injective _ _ hp (by simp) hs'.symm).1
    · rw [hcore]
      exact ⟨p.1, by rw [← h]⟩
  have hB : ∀ k (p : ℝ × ℝ), |p.2| < 1 →
      (G k p ∈ ⋃ i, range (B.upper i) ↔ p.2 = lensHeight p.1) := by
    refine fun k p hp => ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨σ (em k), ?_⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain rfl := hup k i p hp hi
      rw [hwave] at hi
      obtain ⟨s, hs'⟩ := hi
      obtain ⟨h2, r, hr⟩ := (hG k).injective _ _ hp (h1 s) hs'.symm
      rw [h2, sub_eq_iff_eq_add.1 hr]
      simp [lensHeight, add_comm _ s, Real.sin_add_int_mul_two_pi]
    · rw [hwave]
      exact ⟨p.1, by simp only [← h]⟩
  obtain ⟨H, hH, hH0, hHg⟩ := exists_isBandFamily_of_lenses
    (K := range B.w ∪ (range (B.lower l) ∪ range (B.upper (σ l)))) hG hA hB
    (fun i j hij s q hq he => hij (hem (hlow j (em i) q hq (by rw [he, hcore]; exact ⟨s, rfl⟩))))
    (fun i j hij s q hq he => hij (hem (σ.injective (hup j (σ (em i)) q hq
      (by rw [he, hwave]; exact ⟨s, rfl⟩))))) fun k p hp h => by
        rcases h with h | h | h
        exacts [hGoff k p hp (Or.inl h), hneq k (hlow k l p hp h).symm,
          hneq k (σ.injective (hup k (σ l) p hp h)).symm]
  obtain ⟨H', hH', hpos, hc0, hcg, -⟩ := hH.exists_lensBands (f := fun _ _ => 0)
    (g := fun _ => lensHeight) (fun _ => contDiff_const) (fun _ => contDiff_lensHeight)
    (fun _ _ => rfl) (fun _ s => by simp [lensHeight]) (fun _ _ => by simp) (fun _ => h1)
    fun _ => ⟨0, 0 + π, by
      simpa [lensHeight, div_eq_inv_mul] using
        Surgery.isTwoCrossing_mul_sin_sub (k := 4⁻¹) (by norm_num) 0⟩
  refine ⟨_, σ, l, em, H', hne, hone l (Finset.mem_singleton_self l), hem, fun i =>
    ⟨fun ⟨k, hk⟩ => hk ▸ hneq k, fun hi => ⟨e ⟨i, hi⟩, by simp [em]⟩⟩, hH', hpos, fun k => ?_,
    fun k => ?_⟩
  · rw [hcore, hc0]
    simp only [hH0]
  · rw [hwave, hcg]
    simp only [hHg]

end FurtherProofs.ContactClass

end
