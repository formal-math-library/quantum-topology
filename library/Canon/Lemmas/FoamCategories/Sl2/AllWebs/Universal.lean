/-
The relations of foams between all sl2 webs and the universal construction.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Degrees
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.DrawnValues
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.WordClosures
import Canon.Lemmas.FoamCategories.Sl2.Webs.FoamMatrices
import Canon.Lemmas.FoamCategories.Sl2.Webs.OddShifts

/-!
# Relations of foams are the kernel of the universal construction

A combination of foams between two webs is a relation of the 2-category of all webs if and only if
its surfaces in space evaluate to zero however they are closed off.

* `FoamCat.Sl2.AllWebs.mem_ideal_iff_compositeValues`: **the relations.**
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open FreeAlgebra (ι)
open MvPolynomial (X)
open scoped Polynomial

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {h : Level} {u v : List Row}
  {σ : Cell} {d : ℤ} {n : ℕ} {H : ℤ × ℤ →₀ ℤ}

/-- The webs of a foam that exists have the same sum. -/
theorem sum_eq_of_ne_zero (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v)
    (h0 : σ ≠ 0) : u.sum = v.sum := by
  by_contra huv
  refine h0 ?_
  have : {m : Cell | ∃ d, IsDiag Row.act Gen.reg Gen.dom Gen.cod (some h) u v d ∧
      m = (d.map (ι ℤ)).prod} = ∅ := Set.eq_empty_of_forall_notMem fun m ⟨D, hD, _⟩ =>
    huv (isDrawn_diagram hD).1
  have hσ' := hσ
  rw [cells, this, Submodule.span_empty] at hσ'
  exact (Submodule.mem_bot ℤ).1 hσ'

/-- The pairs of heights of a closed web that shows a web in a square colour this web, up to
constants, which are their heights on its left. -/
theorem colours_sub {c : ℤ} (hn : ∀ p, height h u (nearest n p) = height h u p)
    (h0 : ∀ j, height h u (-(n : ℤ), j) = 0) (hH : ∀ p ∈ box n, H p = c + height h u p)
    (a : HeightFamily H 2) :
    Colours (height h u) (fun x p => squarePair n a.1 x p - a.1 x (-(n : ℤ), -(n : ℤ))) ∧
      ∀ x, ∀ i ≤ -(n : ℤ), ∀ j, squarePair n a.1 x (i, j) = a.1 x (-(n : ℤ), -(n : ℤ)) := by
  have hc := colours_squarePair (W := fun p => c + height h u p) hH (fun p => by rw [hn]) a
  have hmem : (-(n : ℤ), -(n : ℤ)) ∈ box n := mem_box.2 (by dsimp only; omega)
  constructor
  · refine ⟨fun p => ?_, fun x p q hpq => ?_⟩
    · rw [Finset.sum_sub_distrib, hc.1, a.2.sum_apply, hH _ hmem, h0]
      ring
    · simpa using hc.2 x p q hpq
  · intro x
    have hcol : ∀ j, squarePair n a.1 x (-(n : ℤ), j) = squarePair n a.1 x (-(n : ℤ), j + 1) :=
      fun j => by
        have := hc.2 x (-(n : ℤ), j) (-(n : ℤ), j + 1) (by simp [IsNearBrick])
        simp only [h0, sub_self, Follows, Int.sign_zero, or_self] at this
        omega
    have hall : ∀ j, squarePair n a.1 x (-(n : ℤ), j) = squarePair n a.1 x (-(n : ℤ), 0) :=
      fun j => by
        induction j with
        | zero => rfl
        | succ j ih => rw [← hcol, ih]
        | pred j ih => rw [hcol, sub_add_cancel, ih]
    intro i hi j
    have e : nearest n (i, j) = nearest n (-(n : ℤ), j) := by
      refine Prod.ext ?_ rfl
      simp only [nearest, Prod.fst_sup, Prod.fst_inf]
      omega
    rw [squarePair, e, ← squarePair, hall, ← hall (-(n : ℤ)), squarePair, nearest_of_mem_box hmem]

/-- The levels of a pair of heights of a closed web that shows a web. -/
theorem isPath_squarePair {c : ℤ} (hn : ∀ p, height h u (nearest n p) = height h u p)
    (h0 : ∀ j, height h u (-(n : ℤ), j) = 0) (hH : ∀ p ∈ box n, H p = c + height h u p)
    (a : HeightFamily H 2) : IsPath fits rowStep (some h) u
      (pairs (fun x p => squarePair n a.1 x p - a.1 x (-(n : ℤ), -(n : ℤ))) 0 (u.length + 1)) := by
  obtain ⟨h₁, h₂⟩ := colours_sub hn h0 hH a
  have := h₁.isPath (hasRows_height h u) ⟨-n, fun i hi x => by simp [h₂ x i hi.le]⟩
  have e : (fun i => height h u (i, 0 + (u.length : ℤ))) = h := funext fun i => by simp [height]
  rwa [e] at this

/-- The operator of a relation is zero on the colourings of closed webs that vanish on the left of
the web. -/
theorem moveHom_draw_eq_zero (hφ : φ (X 0) ≠ φ (X 1)) (hx : φ (X 0) + φ (X 1) = 0)
    (hh : IsFinite h) (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v)
    (hd : σ ∈ PreCell.homogeneousPart ℤ Gen.degree d)
    (h0 : ∀ s, IsPath fits rowStep (some h) u s →
      evaluation (fun x => φ (X x)) σ (single s 1) = 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ H₀ : ℤ × ℤ →₀ ℤ, (∀ p ∈ box n, H₀ p = height h u p) →
      ∀ (w : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) (b : HeightFamily H₀ 2),
        (∀ x, b.1 x (-(n : ℤ), -(n : ℤ)) = 0) → moveHom φ (draw σ) w b.1 = 0 := by
  classical
  rcases eq_or_ne σ 0 with rfl | hne
  · exact ⟨0, fun n _ H₀ _ w b _ => by simp⟩
  obtain ⟨M, hM⟩ := exists_height_eq (h := h) (sum_eq_of_ne_zero hσ hne)
  obtain ⟨N₁, h₁⟩ := exists_moveHom_draw_single hφ hx hh hσ
  obtain ⟨N₂, h₂⟩ := exists_mem_compositeValues hσ hd
  obtain ⟨N₃, h₃⟩ := hh.exists_height_nearest u
  refine ⟨N₁ + N₂ + N₃ + 1, fun n hn H₀ h₀ w b hb => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨H, hH⟩ := exists_replaced H₀ hM
  obtain ⟨f, hf⟩ := h₂ n (by omega) H₀ H 0 (fun p hp => by
    rw [h₀ p (box_subset_box_succ n hp), zero_add]) hH
  obtain ⟨h₃, h₃'⟩ := h₃ (n + 1) (by omega)
  have hpath := isPath_squarePair (c := 0) h₃ h₃' (fun p hp => by rw [h₀ p hp, zero_add]) b
  simp only [hb, sub_zero] at hpath
  rw [moveHom_congr hf (w := ∑ a : HeightFamily H 2, w a.1 • Pi.single a.1 1) (fun a => by
    simp [Pi.single_apply, Subtype.val_inj]), map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_smul, Pi.smul_apply]
  by_cases hab : ∀ x, ∀ p ∉ box n, a.1 x p = b.1 x p
  · rw [h₁ (n + 1) (by omega) H₀ H h₀ hH b a hb fun x p hp => hab x p fun ⟨h₁, h₂⟩ => by
      push_cast at hp
      omega, h0 _ hpath, Finsupp.zero_apply, smul_zero]
  · rw [moveHom_congr_of_agree hf (w := 0) b fun a' ha' => Pi.single_eq_of_ne (fun h => hab
      fun x p hp => by rw [← ha' x p hp, h]) _, map_zero, Pi.zero_apply, smul_zero]

/-- **The operator of a relation is zero** on all colourings of closed webs that show the web in a
large square. -/
theorem exists_moveHom_draw_eq_zero (hφ : φ (X 0) ≠ φ (X 1)) (hx : φ (X 0) + φ (X 1) = 0)
    (hh : IsFinite h) (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v)
    (hd : σ ∈ PreCell.homogeneousPart ℤ Gen.degree d)
    (h0 : ∀ s, IsPath fits rowStep (some h) u s →
      evaluation (fun x => φ (X x)) σ (single s 1) = 0) :
    ∃ n : ℕ, ∀ (H₀ : ℤ × ℤ →₀ ℤ) (c : ℤ), (∀ p ∈ box n, H₀ p = c + height h u p) →
      ∀ (w : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) (a : HeightFamily H₀ 2), moveHom φ (draw σ) w a.1 = 0 := by
  rcases eq_or_ne σ 0 with rfl | hne
  · exact ⟨0, fun H₀ c _ w b => by simp⟩
  by_cases hs : ∃ s, IsPath fits rowStep (some h) u s
  · obtain ⟨s, hs⟩ := hs
    obtain ⟨M, hM⟩ := exists_height_eq (h := h) (sum_eq_of_ne_zero hσ hne)
    obtain ⟨N₁, h₁⟩ := moveHom_draw_eq_zero hφ hx hh hσ hd h0
    obtain ⟨N₂, h₂⟩ := hh.exists_closure hs
    obtain ⟨N₃, h₃⟩ := exists_mem_compositeValues hσ hd
    refine ⟨N₁ + N₂ + N₃ + 1, fun H₀ c h₀ w a => ?_⟩
    obtain ⟨G, -, hG, -, -, hclos⟩ := h₂ (N₁ + N₂ + N₃ + 1) (by omega)
    obtain ⟨b, e, hb, hab⟩ := hclos H₀ c h₀ a
    obtain ⟨G', hG'⟩ := exists_replaced G hM
    obtain ⟨f, hf⟩ := h₃ (N₁ + N₂ + N₃) (by omega) G G' 0 (fun p hp => by
      rw [hG p (box_subset_box_succ _ hp), zero_add]) hG'
    have hτ : ∀ x, ∀ q ∈ box (N₁ + N₂ + N₃ + 1), (a.1 - b.1) x q = e x := fun x q hq => by
      rw [Pi.sub_apply, Finsupp.sub_apply, hab x q hq, add_sub_cancel_right]
    rw [← add_sub_cancel b.1 a.1]
    rcases Int.even_or_odd (e 1) with he | he
    · rw [moveHom_add hφ ⟨e, he, hτ⟩ hf]
      exact h₁ _ (by omega) G hG _ b hb
    · rw [moveHom_add_of_odd hφ he hτ hf, h₁ _ (by omega) G hG _ b hb, mul_zero]
  · obtain ⟨N, hN⟩ := hh.exists_height_nearest u
    exact ⟨N, fun H₀ c h₀ w a =>
      (hs ⟨_, isPath_squarePair (hN N le_rfl).1 (hN N le_rfl).2 h₀ a⟩).elim⟩

/-- The variables of the two pigments give the values of closed foams. -/
theorem exists_oppositeVars : ∃ (θ : ℤ[X] →+* RatFunc ℚ) (φ : MvPolynomial (Fin 2) ℤ →+* RatFunc ℚ),
    Function.Injective θ ∧ (∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) ∧ φ (X 0) ≠ φ (X 1) ∧
      φ (X 0) + φ (X 1) = 0 ∧ (fun x => φ (X x)) = oppositeVars := by
  let θ : ℤ[X] →+* RatFunc ℚ :=
    (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  let φ : MvPolynomial (Fin 2) ℤ →+* RatFunc ℚ :=
    θ.comp (MvPolynomial.aeval ![Polynomial.X, -Polynomial.X]).toRingHom
  have hθ : θ Polynomial.X = RatFunc.X := by simp [θ]
  have h₀ : φ (X 0) = RatFunc.X := by simp [φ, hθ]
  have h₁ : φ (X 1) = -RatFunc.X := by simp [φ, hθ]
  refine ⟨θ, φ, ?_, fun _ => rfl, ?_, by rw [h₀, h₁, add_neg_cancel], funext fun x => ?_⟩
  · exact (RatFunc.algebraMap_injective ℚ).comp
      (Polynomial.map_injective _ (RingHom.injective_int _))
  · rw [h₀, h₁]
    exact fun h => RatFunc.X_ne_zero (by linear_combination (1 / 2 : RatFunc ℚ) * h)
  · fin_cases x
    exacts [h₀, h₁]

/-- A combination of foams is a sum of homogeneous ones. -/
theorem exists_sum_homogeneous (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v) :
    ∃ g : ℤ →₀ Cell, (g.sum fun _ τ => τ) = σ ∧ ∀ n,
      g n ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v ∧
        g n ∈ PreCell.homogeneousPart ℤ Gen.degree n := by
  have : cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v ≤ ⨆ n,
      cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v ⊓
        PreCell.homogeneousPart ℤ Gen.degree n := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    exact Submodule.mem_iSup_of_mem _ ⟨prod_mem_cells hD, prod_mem_homogeneousPart D⟩
  obtain ⟨g, hg, e⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (this hσ)
  exact ⟨g, e, hg⟩

/-- **A relation acts by zero** on all colourings of closed webs that show its lower web in a large
square. -/
theorem exists_moveHom_eq_zero {φ : MvPolynomial (Fin 2) ℤ →+* RatFunc ℚ} (hφ : φ (X 0) ≠ φ (X 1))
    (hx : φ (X 0) + φ (X 1) = 0) (hvar : (fun x => φ (X x)) = oppositeVars) (hh : IsFinite h)
    (hσ : σ ∈ ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations False) (some h) u v) :
    ∃ n : ℕ, ∀ (H₀ : ℤ × ℤ →₀ ℤ) (c : ℤ), (∀ p ∈ box n, H₀ p = c + height h u p) →
      ∀ (w : (Fin 2 → ℤ × ℤ →₀ ℤ) → RatFunc ℚ) (a : HeightFamily H₀ 2),
        moveHom φ (draw σ) w a.1 = 0 := by
  obtain ⟨g, e, hg⟩ := exists_sum_homogeneous (ideal_le_cells _ _ _ hσ)
  have hgσ : ∀ n, g n = proj ℤ Gen.degree n σ := fun n => by
    rw [← e, Finsupp.sum, map_sum]
    simp only [proj_of_mem (hg _).2]
    simp
  choose N hN using fun n => exists_moveHom_draw_eq_zero hφ hx hh (hg n).1 (hg n).2 (by
    rw [hvar, ← mem_ideal_iff (hg n).1 (hg n).2, hgσ]
    exact proj_mem_ideal Gen.degree (fun _ _ _ _ hρ _ => relations_homogeneous hρ) hσ n)
  refine ⟨g.support.sup N, fun H₀ c h₀ w a => ?_⟩
  rw [← e, Finsupp.sum, map_sum, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun n hn => hN n H₀ c
    (fun p hp => h₀ p (box_mono (Finset.le_sup hn) hp)) w a

/-- **Relations are the kernel of the universal construction**: a combination of foams is a relation
if and only if its surfaces, drawn in any closed web that shows the lower web in a large square,
evaluate to zero however they are closed off. -/
theorem mem_ideal_iff_compositeValues (hh : IsFinite h)
    (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v) :
    σ ∈ ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations False) (some h) u v ↔
      ∃ n : ℕ, ∀ (H₀ H : ℤ × ℤ →₀ ℤ) (c : ℤ) f, (∀ p ∈ box n, H₀ p = c + height h u p) →
        (draw σ, f) ∈ ⨆ d, compositeValues Set.univ H₀ H d → f = 0 := by
  classical
  obtain ⟨θ, φ, hθ, hφθ, hφ, hx, hvar⟩ := exists_oppositeVars
  obtain ⟨g, e, hg⟩ := exists_sum_homogeneous hσ
  have hdraw : draw σ = ∑ n ∈ g.support, draw (g n) := by rw [← e, Finsupp.sum, map_sum]
  constructor
  · intro hσ'
    obtain ⟨n, hn⟩ := exists_moveHom_eq_zero hφ hx hvar hh hσ'
    obtain ⟨γ, hγ⟩ := exists_gauge 2
    refine ⟨n, fun H₀ H c f h₀ hf => funext₂ fun A B => hθ ?_⟩
    rw [map_iSup_compositeValue hφθ hφ hγ hf, vectorSum_apply, Pi.zero_apply, Pi.zero_apply,
      map_zero]
    exact Finset.sum_eq_zero fun b _ => by rw [hn H₀ c h₀, mul_zero]
  · rintro ⟨n, hn⟩
    refine (mem_ideal_iff_evaluation hσ).2 fun s hs => ?_
    rcases eq_or_ne σ 0 with rfl | hne
    · simp [evaluation]
    obtain ⟨M, hM⟩ := exists_height_eq (h := h) (sum_eq_of_ne_zero hσ hne)
    obtain ⟨N₁, h₁⟩ := actsBy_draw hφ hx hh hσ
    obtain ⟨N₂, h₂⟩ := hh.exists_closure hs
    choose N₃ h₃ using fun n => exists_mem_compositeValues (hg n).1 (hg n).2
    obtain ⟨m, hm⟩ : ∃ m, m = n + N₁ + N₂ + g.support.sup N₃ := ⟨_, rfl⟩
    obtain ⟨H₀, b, h₀, hb, hbs, -⟩ := h₂ m (by omega)
    obtain ⟨H, hH⟩ := exists_replaced H₀ hM
    choose! f hf using fun n (hn : n ∈ g.support) => h₃ n m
      ((Finset.le_sup (f := N₃) hn).trans (by omega)) H₀ H 0 (fun p hp => by
        rw [h₀ p hp, zero_add]) hH
    have hsum : (draw σ, ∑ n ∈ g.support, f n) ∈ ⨆ d, compositeValues Set.univ H₀ H d := by
      rw [hdraw, prod_mk_sum]
      exact sum_mem fun n hn => Submodule.mem_iSup_of_mem n
        (compositeValues_mono (Set.subset_univ _) (hf n hn))
    rw [hn H₀ H 0 _ (fun p hp => by rw [h₀ p (box_mono (by omega) hp), zero_add]) hsum] at hsum
    ext t
    have key := h₁ m (by omega) H₀ H h₀ hH b.1 hb _ (fun s => single s 1 t) (fun _ => rfl) b
    rw [moveHom_eq_zero hφθ hφ hsum, seen, if_pos fun _ _ _ => rfl, linearCombination_single_apply,
      hbs, hvar] at key
    exact key.symm

end FoamCat.Sl2.AllWebs
