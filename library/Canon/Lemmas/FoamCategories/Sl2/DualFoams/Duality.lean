/-
Maps between coloured ladders as combinations of foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.DualFoams.Bent
import Canon.Lemmas.FoamCategories.Sl2.DualFoams.Closed

/-!
# Maps between coloured ladders as combinations of foams

A linear map from the coloured ladders of `u` to those of `v` that keeps the ends is a combination
of foams from `u` to `v`.  The coefficients are traces: the map is closed off by a foam from the
trivial ladder to `u` above its reverse, a foam from `v` above the reverse of `u` to the trivial
ladder, and spheres on the uprights.

## Main definitions and results

* `FoamCat.Sl2.closing`: the trace of a map between coloured ladders.
* `FoamCat.Sl2.exists_dual_foams`: the combination of foams.
-/

open PresentedBicategory
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2

open Colouring

variable {m : ℕ} {ℓ ℓ' : Labels m} {u v : List (Rung m)}

/-- The trace of an operator `f` on coloured ladders of `u`, closed by `h` and `g`. -/
def closing {K : Type*} [Field K] (x : Bool → K) (ℓ' : Labels m)
    (f : List (Colouring m) → (List (Colouring m) →₀ K)) (u : List (Rung m)) (g h : Cell m) : K :=
  ∑ c : Colouring m with labels c = ℓ',
    (∏ j with ℓ' j = 1, (x (c true j) - x (!c true j))⁻¹) *
      evaluation x g (labelOp (fun _ : Unit => f) 0 u.length ()
        (evaluation x h (single [c] 1))) [c]

/-- The colourings of a ladder above the reverse of another one. -/
theorem exists_halves {w z : List (Rung m)} (hz : wordAct Rung.act z (some ℓ') = some ℓ)
    {r : List (Colouring m)} (hr : IsPath fits rungMove (some ℓ') (w ++ z) r) :
    ∃ A b B, r = A ++ b :: B ∧ IsPath fits rungMove (some ℓ) w (A ++ [b]) ∧
      IsPath fits rungMove (some ℓ') z (b :: B) ∧ B.length = z.length := by
  obtain ⟨A, b, B, rfl, hA, hB⟩ := isChain_append_iff.1 hr.1
  obtain ⟨R, hR, hfit⟩ := hr.2
  have hR' : (b :: B).getLast? = some R := by simpa using hR
  refine ⟨A, b, B, rfl, ⟨hA, b, by simp, ?_⟩, ⟨hB, R, hR', hfit⟩, by simpa using hB.length_eq⟩
  have e := wordAct_labels hB rfl hR'
  rwa [← hfit, hz] at e

/-- **Maps between coloured ladders are combinations of foams.** -/
theorem exists_dual_foams (hu : wordAct Rung.act u (some ℓ) = some ℓ')
    (hv : wordAct Rung.act v (some ℓ) = some ℓ') :
    ∃ (n : ℕ) (e g : Fin n → Cell m) (h : Cell m), (∀ i, e i ∈ foamCells (some ℓ) u v) ∧
      h ∈ foamCells (some ℓ') [] (u ++ revWord u) ∧ IsMirrored ℓ' h ∧
      (∀ i, g i ∈ foamCells (some ℓ') (v ++ revWord u) []) ∧
      ∀ {K : Type} [Field K] {x : Bool → K}, x false ≠ x true → x false + x true = 0 →
        ∀ f : List (Colouring m) → (List (Colouring m) →₀ K),
          (∀ s, IsPath fits rungMove (some ℓ) u s → f s ∈ Finsupp.supported K K
            {t | IsPath fits rungMove (some ℓ) v t ∧ t.head? = s.head? ∧
              t.getLast? = s.getLast?}) →
          ∀ s, IsPath fits rungMove (some ℓ) u s →
            f s = ∑ i, closing x ℓ' f u (g i) h • evaluation x (e i) (single s 1) := by
  obtain ⟨h, hh, k, hk, hmir, hzig⟩ := bends_revWord hu
  obtain ⟨ι, _, e, g, he, hg, hd⟩ :=
    hasDualFoams (w := v ++ revWord u) (wordAct_append_of_eq (wordAct_revWord hu) hv)
  let σ := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => whisk ℤ [] u (e (σ i)) * whisk ℤ v [] k, fun i => g (σ i), h,
    fun i => mul_mem_cells (Hom₂.whisk_mem_cells_of_eq _ _ hu (by simp) rfl (he _))
      (Hom₂.whisk_mem_cells_of_eq _ _ rfl (by simp) (by simp) hk), hh, hmir, fun i => hg _,
    fun {K} _ {x} hx h0 f hf s hs => ?_⟩
  rw [Equiv.sum_comp σ fun i => closing x ℓ' f u (g i) h •
    evaluation x (whisk ℤ [] u (e i) * whisk ℤ v [] k) (single s 1)]
  have hru := wordAct_revWord hu
  have hlu : (revWord u).length = u.length := by simp [revWord]
  obtain ⟨d, s', rfl⟩ := hs.1.exists_cons
  have hlen : s'.length = u.length := by simpa using hs.1.length_eq
  have hdl : labels d = ℓ' := by
    obtain ⟨b, hb, hfit⟩ := hs.2
    have e := wordAct_labels hs.1 rfl hb
    rw [← hfit, hu] at e
    exact (Option.some_injective _ e).symm
  set F := labelOp (fun _ : Unit => f) 0 u.length () with hF
  -- the map on the upper half of a coloured ladder
  have hFr : ∀ {A b B}, List.length B = u.length →
      F (single (A ++ b :: B) 1) = embed K [] B (f (A ++ [b])) := fun {A b B} hB => by
    have e := labelOp_single_context (k := K) (fun _ : Unit => f) () (pre := []) (t := A ++ [b])
      (post := B) rfl hB
    simpa using e
  have hFh : ∀ c, labels c = ℓ' → F (evaluation x h (single [c] 1)) ∈ Finsupp.supported K K
      {r | IsPath fits rungMove (some ℓ') (v ++ revWord u) r ∧ r.head? = some c ∧
        r.getLast? = some c} := fun c hc => by
    refine map_mem_of_forall_single F (fun r hr => ?_) (evaluation_mem hx hh
      (s := [c]) ⟨⟨c, rfl⟩, c, rfl, congrArg some hc.symm⟩)
    obtain ⟨A, b, B, rfl, hA, hB, hBl⟩ := exists_halves hru hr.1
    rw [hFr (hBl.trans hlu)]
    refine map_mem_of_forall_single _ (fun t ht => ?_) (hf _ hA)
    obtain ⟨A', rfl⟩ := List.getLast?_eq_some_iff.1 (ht.2.2.trans (by simp : _ = some b))
    rw [embed_single]
    refine Finsupp.single_mem_supported K _
      ⟨⟨isChain_append_iff.2 ⟨A', b, B, by simp, ht.1.1, hB.1⟩, ?_⟩, ?_, ?_⟩
    · simpa using hB.2
    · have e := ht.2.1
      have e' := hr.2.1
      cases A <;> cases A' <;> simp_all
    · simpa using hr.2.2
  have hcl : ∀ i, closing x ℓ' f u (g i) h = ∑ c : Colouring m with labels c = ℓ',
      sphereWeight x c * evaluation x (g i) (F (evaluation x h (single [c] 1))) [c] := fun i => by
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [sphereWeight_eq (Finset.mem_filter.1 hc).2]
  -- the foams to the ladder above the reverse of `u` add up to the map
  have hsum : ∑ i, closing x ℓ' f u (g i) h • evaluation x (e i) (single [d] 1) =
      F (evaluation x h (single [d] 1)) := by
    simp_rw [hcl, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun c hc => (hd hx h0).apply hdl
      (hFh c (Finset.mem_filter.1 hc).2), Finset.sum_ite_eq, if_pos (by simpa using hdl)]
  -- a foam beside the path that is bent down
  have hbelow : ∀ (c : Cell m) (w : List (Rung m)), evaluation x (whisk ℤ [] u c * whisk ℤ w [] k)
      (single (d :: s') 1) =
        evaluation x (whisk ℤ w [] k) (embed K [] s' (evaluation x c (single [d] 1))) :=
    fun c w => by
      rw [evaluation_mul, ← evaluation_whisk (u := []) (v := u) rfl hlen, embed_single]
      simp
  have hcomm : ∀ r, IsPath fits rungMove (some ℓ') (u ++ revWord u) r ∧ r.head? = some d ∧
      r.getLast? = some d → evaluation x (whisk ℤ v [] k) (embed K [] s' (F (single r 1))) =
        Finsupp.linearCombination K f (evaluation x (whisk ℤ u [] k)
          (embed K [] s' (single r 1))) := fun r hr => by
    obtain ⟨A, b, B, rfl, hA, hB, hBl⟩ := exists_halves hru hr.1
    obtain ⟨C, hC⟩ : ∃ C, b :: B = C ++ [d] :=
      List.getLast?_eq_some_iff.1 (by simpa using hr.2.2)
    have hq : IsPath fits rungMove (some ℓ) (revWord u ++ u) (b :: (B ++ s')) := by
      have e : b :: (B ++ s') = C ++ d :: s' := by rw [← List.cons_append, hC]; simp
      refine ⟨isChain_append_iff.2 ⟨C, d, s', e, hC ▸ hB.1, hs.1⟩, ?_⟩
      rw [e]
      simpa using hs.2
    have hκ : ∀ {w : List (Rung m)} {A' : List (Colouring m)}, A'.length = w.length →
        evaluation x (whisk ℤ w [] k) (single (A' ++ b :: (B ++ s')) 1) =
          evaluation x k (single (b :: (B ++ s')) 1) [b] • single (A' ++ [b]) 1 :=
      fun {w A'} hw => by
        have e := evaluation_whisk (x := x) (c := k) (v := []) (post := []) hw rfl
          (single (b :: (B ++ s')) 1)
        rw [evaluation_closed hx hk hq rfl, embed_single, map_smul, embed_single] at e
        simpa using e
    rw [hFr (hBl.trans hlu), embed_embed, embed_single,
      show [] ++ (A ++ b :: B) ++ s' = A ++ b :: (B ++ s') by simp,
      hκ (by simpa using hA.1.length_eq), map_smul, Finsupp.linearCombination_single, one_smul]
    refine map_eq_of_forall_single (evaluation x (whisk ℤ v [] k) ∘ₗ embed K ([] ++ []) (B ++ s'))
      (evaluation x k (single (b :: (B ++ s')) 1) [b] • LinearMap.id) (fun t ht => ?_) (hf _ hA)
    obtain ⟨A', rfl⟩ := List.getLast?_eq_some_iff.1 (ht.2.2.trans (by simp : _ = some b))
    rw [LinearMap.comp_apply, embed_single, LinearMap.smul_apply, LinearMap.id_apply,
      ← hκ (by simpa using ht.1.1.length_eq)]
    simp
  have hz := evaluation_eq_zero_of_mem hx h0 (ideal_le_cells _ _ _ hzig) hzig hs
  rw [evaluation, map_sub, pathOp_one, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    ← evaluation, hbelow] at hz
  have hall := map_eq_of_forall_single
    (evaluation x (whisk ℤ v [] k) ∘ₗ embed K [] s' ∘ₗ F)
    (Finsupp.linearCombination K f ∘ₗ evaluation x (whisk ℤ u [] k) ∘ₗ embed K [] s') hcomm
    (evaluation_mem hx hh (s := [d]) ⟨⟨d, rfl⟩, d, rfl, congrArg some hdl.symm⟩)
  simp only [LinearMap.comp_apply] at hall
  rw [hz, Finsupp.linearCombination_single, one_smul] at hall
  rw [← hall, ← hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbelow, map_smul, map_smul]

end FoamCat.Sl2

end
