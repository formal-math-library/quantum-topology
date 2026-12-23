/-
Bigraded homology as the classes of the total complex.
-/
import Canon.Lemmas.KhovanovStudies.KunnethPID.Total
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Totalisation
import Canon.LinkPoly.FoamEvaluation.Homology

/-!
# Bigraded homology in the total complex

For a complex of modules with projections to its degrees that commute with the differential, the
sum of the homologies of all bidegrees is the module of classes of the total complex.

## Main definitions

* `KhovanovStudies.LasagnaKuenneth.toTotalClasses`: the map to the classes of the total complex.

## Main results

* `KhovanovStudies.LasagnaKuenneth.bijective_toTotalClasses`: **it is bijective.**
-/

open GlFoam
open scoped DirectSum
open LinearMap (ker range)

noncomputable section

namespace KhovanovStudies.LasagnaKuenneth

variable {k : Type} [CommRing k] {C : ℤ → Type} [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)]
  (d : ∀ i i', C i →ₗ[k] C i') (P : ∀ i, ℤ → Submodule k (C i))

/-- The cycles of one bidegree among the cycles of the total complex. -/
def cycleInTotal (p : ℤ × ℤ) :
    ↥(P p.1 p.2 ⊓ ker (d p.1 (p.1 + 1))) →ₗ[k] ker (totalMap fun i => d i (i + 1)) :=
  ((DirectSum.lof k ℤ C p.1).comp (Submodule.subtype _)).codRestrict _ fun x => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, totalMap_lof,
      LinearMap.mem_ker.1 x.2.2, map_zero]

/-- The homology of one bidegree in the classes of the total complex. -/
def bidegreeToTotal (p : ℤ × ℤ) :
    BigradedHomology d P p.1 p.2 →ₗ[k] KunnethPID.classes (totalMap fun i => d i (i + 1)) :=
  Submodule.mapQ _ _ (cycleInTotal d P p) (by
    rintro x ⟨w, -, hw⟩
    refine ⟨DirectSum.lof k ℤ C (p.1 - 1) w, ?_⟩
    have key : ∀ a (_ : a = p.1), DirectSum.lof k ℤ C a (d (p.1 - 1) a w) =
        DirectSum.lof k ℤ C p.1 x.1 := fun a ha => by subst ha; exact congrArg _ hw
    exact (totalMap_lof _ _ _).trans (key _ (sub_add_cancel p.1 1)))

/-- The homology of all bidegrees in the classes of the total complex. -/
def toTotalClasses :
    (⨁ p : ℤ × ℤ, BigradedHomology d P p.1 p.2) →ₗ[k]
      KunnethPID.classes (totalMap fun i => d i (i + 1)) :=
  DirectSum.toModule k (ℤ × ℤ) _ (bidegreeToTotal d P)

/-- The class in the total complex of the class of a cycle. -/
theorem toTotalClasses_lof {p : ℤ × ℤ} (x : ↥(P p.1 p.2 ⊓ ker (d p.1 (p.1 + 1)))) :
    toTotalClasses d P (DirectSum.lof k (ℤ × ℤ) (fun p => BigradedHomology d P p.1 p.2) p
      (Submodule.Quotient.mk x)) = Submodule.Quotient.mk (cycleInTotal d P p x) := by
  rw [toTotalClasses, DirectSum.toModule_lof]
  rfl

variable {d P} (π : ∀ i, ℤ → C i →ₗ[k] C i)

set_option maxHeartbeats 800000 in
/-- **The homology of all bidegrees is the classes of the total complex.** -/
theorem bijective_toTotalClasses (hπ : ∀ i j x, π i j x ∈ P i j)
    (hπP : ∀ i j e x, x ∈ P i e → π i j x = if e = j then x else 0)
    (htop : ∀ i, ⨆ j, P i j = ⊤)
    (hcomm : ∀ i j x, d i (i + 1) (π i j x) = π (i + 1) j (d i (i + 1) x)) :
    Function.Bijective (toTotalClasses d P) := by
  classical
  -- representatives
  let Z : ℤ × ℤ → Type := fun p => ↥(P p.1 p.2 ⊓ ker (d p.1 (p.1 + 1)))
  let rep : (⨁ p, Z p) →ₗ[k] ⨁ p : ℤ × ℤ, BigradedHomology d P p.1 p.2 :=
    DirectSum.lmap fun p => Submodule.mkQ _
  let tot : (⨁ p, Z p) →ₗ[k] ker (totalMap fun i => d i (i + 1)) :=
    DirectSum.toModule k (ℤ × ℤ) _ (cycleInTotal d P)
  have hrep : ∀ c, toTotalClasses d P (rep c) = Submodule.Quotient.mk (tot c) := fun c => by
    refine LinearMap.congr_fun (f := toTotalClasses d P ∘ₗ rep)
      (g := Submodule.mkQ _ ∘ₗ tot) (DirectSum.linearMap_ext k fun p => LinearMap.ext fun x => ?_) c
    simp only [LinearMap.comp_apply, rep, tot, DirectSum.lmap_lof, DirectSum.toModule_lof,
      Submodule.mkQ_apply]
    exact toTotalClasses_lof d P x
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨c, rfl⟩ : ∃ c, rep c = y :=
      (DirectSum.lmap_surjective _).2 (fun p => Submodule.mkQ_surjective _) y
    have h0 : tot c ∈ (range (totalMap fun i => d i (i + 1))).submoduleOf _ :=
      (Submodule.Quotient.mk_eq_zero _).1 ((hrep c).symm.trans hy)
    obtain ⟨w, hw⟩ := h0
    refine DirectSum.ext_component k fun ⟨i₀, j₀⟩ => ?_
    rw [map_zero]
    show DirectSum.component k (ℤ × ℤ) (fun p => BigradedHomology d P p.1 p.2) (i₀, j₀) (rep c) = 0
    -- the component of the bidegree in the total cycle
    have hp : π i₀ j₀ (DirectSum.component k ℤ C i₀ (tot c).1) =
        (DirectSum.component k (ℤ × ℤ) Z (i₀, j₀) c).1 := by
      refine LinearMap.congr_fun
        (f := π i₀ j₀ ∘ₗ DirectSum.component k ℤ C i₀ ∘ₗ
          (ker (totalMap fun i => d i (i + 1))).subtype ∘ₗ tot)
        (g := (P i₀ j₀ ⊓ ker (d i₀ (i₀ + 1))).subtype ∘ₗ DirectSum.component k (ℤ × ℤ) Z (i₀, j₀))
        (DirectSum.linearMap_ext k fun q => LinearMap.ext fun x => ?_) c
      simp only [LinearMap.comp_apply, tot, DirectSum.toModule_lof, cycleInTotal,
        LinearMap.codRestrict_apply, Submodule.subtype_apply, DirectSum.component.of]
      by_cases h₁ : q.1 = i₀
      · obtain ⟨q₁, q₂⟩ := q
        obtain rfl : i₀ = q₁ := h₁.symm
        rw [dif_pos rfl]
        show π i₀ j₀ x.1 = _
        rw [hπP _ _ q₂ _ x.2.1]
        by_cases h₂ : q₂ = j₀
        · subst h₂
          rw [if_pos rfl, dif_pos rfl]
        · rw [if_neg h₂, dif_neg fun e => h₂ (congrArg Prod.snd e)]
          rfl
      · rw [dif_neg h₁, map_zero, dif_neg fun e => h₁ (congrArg Prod.fst e)]
        rfl
    -- the component of the boundary
    have hcomp : ∀ (w : ⨁ i, C i), DirectSum.component k ℤ C i₀ (totalMap (fun i => d i (i + 1)) w)
        = d (i₀ - 1) i₀ (DirectSum.component k ℤ C (i₀ - 1) w) := fun w => by
      refine LinearMap.congr_fun
        (f := DirectSum.component k ℤ C i₀ ∘ₗ totalMap fun i => d i (i + 1))
        (g := d (i₀ - 1) i₀ ∘ₗ DirectSum.component k ℤ C (i₀ - 1))
        (DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => ?_) w
      simp only [LinearMap.comp_apply, totalMap_lof, DirectSum.component.of]
      by_cases h : i = i₀ - 1
      · subst h
        rw [dif_pos rfl, dif_pos (sub_add_cancel i₀ 1)]
        have key : ∀ a (ha : a = i₀), ha ▸ d (i₀ - 1) a x = d (i₀ - 1) i₀ x := fun a ha => by
          subst ha; rfl
        exact key _ (sub_add_cancel i₀ 1)
      · rw [dif_neg fun e : i + 1 = i₀ => h (by omega), dif_neg h, map_zero]
    have hcomm' : ∀ a (_ : i₀ - 1 + 1 = a) (u : C (i₀ - 1)),
        π a j₀ (d (i₀ - 1) a u) = d (i₀ - 1) a (π (i₀ - 1) j₀ u) := fun a ha u => by
      subst ha; exact (hcomm _ _ _).symm
    have hc : DirectSum.component k (ℤ × ℤ) (fun p => BigradedHomology d P p.1 p.2) (i₀, j₀)
        (rep c) = Submodule.Quotient.mk (DirectSum.component k (ℤ × ℤ) Z (i₀, j₀) c) :=
      LinearMap.congr_fun
        (f := DirectSum.component k (ℤ × ℤ) (fun p => BigradedHomology d P p.1 p.2) (i₀, j₀) ∘ₗ rep)
        (g := Submodule.mkQ _ ∘ₗ DirectSum.component k (ℤ × ℤ) Z (i₀, j₀))
        (DirectSum.linearMap_ext k fun q => LinearMap.ext fun x => by
          simp only [LinearMap.comp_apply, rep, DirectSum.lmap_lof, DirectSum.component.of]
          by_cases h : q = (i₀, j₀)
          · subst h; rw [dif_pos rfl, dif_pos rfl]
          · rw [dif_neg h, dif_neg h, map_zero]) c
    rw [hc, Submodule.Quotient.mk_eq_zero]
    refine ⟨π (i₀ - 1) j₀ (DirectSum.component k ℤ C (i₀ - 1) w), hπ _ _ _, ?_⟩
    rw [← hcomm' _ (sub_add_cancel i₀ 1), ← hcomp, hw]
    exact hp
  · intro y
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    suffices h : z ∈ Submodule.map (ker (totalMap fun i => d i (i + 1))).subtype (range tot) by
      obtain ⟨_, ⟨c, rfl⟩, hc⟩ := h
      exact ⟨rep c, (hrep c).trans (congrArg Submodule.Quotient.mk (Subtype.ext hc))⟩
    rw [← DirectSum.sum_support_of z]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp (P i) _).1
      ((htop i).ge (Submodule.mem_top (x := z i)))
    rw [← DirectSum.lof_eq_of k, ← hsum, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hker : f j ∈ ker (d i (i + 1)) := by
      have hproj : π i j (z i) = f j := by
        rw [← hsum, Finsupp.sum, map_sum, Finset.sum_congr rfl fun e _ => hπP i j e _ (hf e),
          Finset.sum_ite_eq']
        exact ite_eq_left_iff.2 fun h => (Finsupp.notMem_support_iff.1 h).symm
      have hdz : d i (i + 1) (z i) = 0 := by
        have h := congrArg (DirectSum.component k ℤ C (i + 1)) (LinearMap.mem_ker.1 hz)
        rw [map_zero] at h
        refine Eq.trans ?_ h
        refine LinearMap.congr_fun (f := d i (i + 1) ∘ₗ DirectSum.component k ℤ C i)
          (g := DirectSum.component k ℤ C (i + 1) ∘ₗ totalMap fun i => d i (i + 1))
          (DirectSum.linearMap_ext k fun a => LinearMap.ext fun x => ?_) z
        simp only [LinearMap.comp_apply, totalMap_lof, DirectSum.component.of]
        by_cases h : a = i
        · subst h; rw [dif_pos rfl, dif_pos rfl]
        · rw [dif_neg h, dif_neg fun e : a + 1 = i + 1 => h (by omega), map_zero]
      rw [LinearMap.mem_ker, ← hproj, hcomm, hdz, map_zero]
    exact ⟨tot (DirectSum.lof k (ℤ × ℤ) Z (i, j) ⟨f j, hf j, hker⟩), ⟨_, rfl⟩,
      congrArg Subtype.val (DirectSum.toModule_lof k (ι := ℤ × ℤ) (M := Z) (i, j)
        (φ := cycleInTotal d P) _)⟩

end KhovanovStudies.LasagnaKuenneth
