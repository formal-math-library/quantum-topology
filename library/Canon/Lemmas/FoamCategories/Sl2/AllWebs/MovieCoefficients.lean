/-
Movies between sl2 ladders as combinations of elementary foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.LadderHeights
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.DrawnPieces
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.WideSurroundings
import Canon.Lemmas.FoamCategories.Sl2.Webs.FoamMatrices
import Canon.Lemmas.FoamCategories.Sl2.Webs.LadderMatrices
import Canon.Lemmas.FoamCategories.Sl2.Webs.MovieFoams

/-!
# Movies between ladders as combinations of elementary foams

A ladder is drawn in a closed web over its mirror image, with nothing on the left and right, and in
the room round it all kinds of surfaces can be made of membranes and dots. On the coloured ladders
such a surface acts like a combination of finitely many foams between ladders, which do not depend
on the surface; the coefficients are symmetric polynomials. For the surface is a foam between the
closed webs, and such foams are known by pairing them with a dual family
(`FoamCat.Sl2.exists_coefficients`).

* `FoamCat.Sl2.IsComposite.exists_foam`: composites of membranes and dots are foams.
* `FoamCat.Sl2.IsComposite.eq_of_moveHom_ne_zero`: nothing changes where no move takes place.
* `FoamCat.Sl2.exists_coefficients_of_composites`: **the coefficients.**
-/

open PresentedBicategory GlFoam GlFoam.Brick GlFoam.FoamBetween FloerLinks
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {K : Type} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {H₀ H : ℤ × ℤ →₀ ℤ}
  {R : Set (ℤ × ℤ)} {d : ℤ} {l : List Move} {T : Continuation H₀ H}
  {g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2}

/-- Composites are foams between their webs. -/
theorem IsComposite.exists_foam (h : IsComposite R l T d) : ∃ D : FoamBetween (web H₀) (web H),
    ∀ A : FoamBetween PlaneWeb.empty (web H₀),
      colourVector 2 (T _ A) = colourVector 2 (A.stack D) := by
  have step : ∀ {H H' : ℤ × ℤ →₀ ℤ} {D : FoamBetween (web H₀) (web H)}
      (E : FoamBetween (web H) (web H')) {B : FoamBetween PlaneWeb.empty (web H)}
      (A : FoamBetween PlaneWeb.empty (web H₀)), colourVector 2 B = colourVector 2 (A.stack D) →
      colourVector 2 (B.stack E) = colourVector 2 (A.stack (D.stack E)) := fun E B A e => by
    rw [colourVector_stack, e, colourVector_stack, colourVector_stack, colourMatrix_stack,
      Matrix.vecMul_vecMul]
  induction h with
  | nil => exact ⟨productFoam (web H₀), fun A => (colourVector_stack_productFoam
      (hasIntegralSplitting_web 2 H₀).isDualWeb.isFillable A).symm⟩
  | membrane _ _ _ _ _ ih =>
    obtain ⟨D, hD⟩ := ih
    exact ⟨_, fun A => step _ A (hD A)⟩
  | @dot _ H _ _ _ e _ _ ih =>
    obtain ⟨D, hD⟩ := ih
    exact ⟨D.stack (dottedProduct (web H) e), fun A => (colourVector_stack_dottedProduct
      (hasIntegralSplitting_web 2 H).isDualWeb _).symm.trans (step _ A (hD A))⟩

/-- **The entries of composites.** -/
theorem IsComposite.foamEntry_eq (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    (h : IsComposite R l T d) {D : FoamBetween (web H₀) (web H)}
    (hD : ∀ A : FoamBetween PlaneWeb.empty (web H₀),
      colourVector 2 (T _ A) = colourVector 2 (A.stack D))
    (b₀ : HeightFamily H₀ 2) (b : HeightFamily H 2) :
    specialValue φ (g H b) * foamEntry φ D b₀ b = specialValue φ (g H₀ b₀) *
      moveHom φ (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod (Pi.single b.1 1) b₀.1 := by
  have := (hg.isSpecialUnit (injective_of_ne hφ) b₀).2
  have e := h.hasMatrix hφ hg hD (Pi.single b.1 1) b₀
  simp only [Pi.single_apply, Subtype.val_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at e
  rw [e, familyMatrix]
  field_simp

/-- Composites change only the heights of the bricks where they take place. -/
theorem IsComposite.eq_of_moveHom_ne_zero (h : IsComposite R l T d) {b₀ : HeightFamily H₀ 2}
    {b : HeightFamily H 2} (hb : moveHom φ (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod
      (Pi.single b.1 1) b₀.1 ≠ 0) (x : Fin 2) {z : ℤ × ℤ} (hz : z ∉ R) : b.1 x z = b₀.1 x z := by
  by_contra hne
  exact hb (h.moveHom_apply_eq_zero b₀ fun a ha =>
    Pi.single_eq_of_ne (fun e : a.1 = b.1 => hne (e ▸ ha x z hz)) 1)

/-- The entries of a combination of elementary foams, with the factors of the webs and without. -/
theorem cellEntry_eq (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g) (c : Cell m) (p q : Rows m)
    (b₀ : HeightFamily H₀ 2) (b : HeightFamily H 2) :
    specialValue φ (g H b) * cellEntry φ g c p q b₀ b =
      specialValue φ (g H₀ b₀) * cellMatrix φ p q H₀ H c b₀ b := by
  classical
  have hb := (hg.isSpecialUnit (injective_of_ne hφ) b).2
  rw [cellEntry, cellMatrix_apply]
  split_ifs
  · rw [ladderGauge, ladderGauge]
    have := rowGauge_ne_zero (sub_ne_zero.2 hφ) b.1 q 0
    generalize specialValue φ (g H b) = t at *
    generalize specialValue φ (g H₀ b₀) = t' at *
    field_simp
  · rw [mul_zero, mul_zero]

variable {ℓ ℓ' : Labels m} {u v : List (Rung m)}

/-- **Surfaces round a ladder** act on the coloured ladders like combinations of the foams `e i`
between the ladders `u` and `v`, with symmetric polynomials as coefficients. The surfaces are drawn
between closed webs in which the ladders are seen, with room for `N` bricks on the left and right
and `a` bricks above and below. -/
theorem exists_coefficients_of_composites (hu : wordAct Rung.act u (some ℓ) = some ℓ')
    (hv : wordAct Rung.act v (some ℓ) = some ℓ') :
    ∃ (n : ℕ) (e : Fin n → Cell m), (∀ i, e i ∈ foamCells (some ℓ) u v) ∧
      ∀ (p q : Rows m) (N a : ℕ), p.reduceOption = u → q.reduceOption = v → p.length = q.length →
        ∃ (G₀ G : ℤ × ℤ →₀ ℤ) (B : Set (HeightFamily G₀ 2)), IsSurrounding ℓ p q a G₀ G ∧
          (∀ i j : ℤ, i ≤ 0 → G₀ (i, j) = 0 ∧ G (i, j) = 0) ∧
          (∀ i j : ℤ, m ≤ i → i ≤ m + N → -a ≤ j → j ≤ p.length + a →
            G₀ (i, j) = G₀ (m, 0) ∧ G (i, j) = G (m, 0)) ∧
          (∀ s t, IsPath Colouring.fits Colouring.rungMove (some ℓ) u s →
            IsPath Colouring.fits Colouring.rungMove (some ℓ) v t → t.head? = s.head? →
            t.getLast? = s.getLast? → ∃ b₀ ∈ B, ∃ b : HeightFamily G 2, rowPath b₀.1 p 0 = s ∧
              rowPath b.1 q 0 = t ∧ IsOutside m p.length b₀.1 b.1) ∧
          ∀ {K : Type} [Field K] {θ : Polynomial ℤ →+* K} {φ : MvPolynomial (Fin 2) ℤ →+* K},
            (∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) → φ (X 0) + φ (X 1) = 0 →
            Transcendental ℤ (φ (X 0)) → ∀ {R d F f}, (∀ z ∈ R, -(N : ℤ) < z.1 ∧
              z.1 < (m : ℤ) + N ∧ -(a : ℤ) < z.2 ∧ z.2 < (p.length : ℤ) + a) →
            (F, f) ∈ compositeValues R G₀ G d →
            ∃ σ : Fin n → SymPoly 2 ℤ, ∀ b₀ ∈ B, ∀ b : HeightFamily G 2,
              IsOutside m p.length b₀.1 b.1 → moveHom φ F (Pi.single b.1 1) b₀.1 =
                ∑ i, φ (σ i).1 * cellMatrix φ p q G₀ G (e i) b₀ b := by
  obtain ⟨n, e, c, h, he, hh, hrev, hc, hdual⟩ := exists_dual_foams hu hv
  obtain ⟨L, hL⟩ := exists_mem_surfaceValues_of_mem_foamCells hh
  choose L' hL' using fun i => exists_mem_surfaceValues_of_mem_foamCells (hc i)
  refine ⟨n, e, he, ?_⟩
  rintro p q N a rfl rfl hpq
  obtain ⟨w, G₀, G, O, hw, hn, hG, hG₀, hG', hO₀, hO₁, hO₂, hO, hfam, left, right⟩ :=
    exists_mirror_wide hu hv hpq N a (max L (Finset.univ.sup L'))
  refine ⟨G₀, G, {b | (∃ o : HeightFamily O 2, IsOutside m (p ++ w).length o.1 b.1) ∧
    (rowPath b.1 (p ++ w) 0).reverse = rowPath b.1 (p ++ w) 0}, hG, left,
    fun i j h₁ h₂ h₃ h₄ => right i j h₁ h₂ h₃ (by simp; omega), fun s t hs ht hst hst' => ?_, ?_⟩
  · -- coloured ladders over the mirror image of the first one
    have hR := isPath_append_reverse hu hs hs.1 rfl
    have hR' := isPath_append_reverse hu hs ht.1 hst'
    rw [← hw, ← List.reduceOption_append] at hR hR'
    obtain ⟨x, s', rfl⟩ := hs.1.exists_cons
    obtain ⟨x', t', rfl⟩ := ht.1.exists_cons
    obtain rfl : x' = x := by simpa using hst
    obtain ⟨o, ho⟩ := hO.exists_eq x' (by
      obtain ⟨z, hz, hz'⟩ := hs.2
      have := hs.1.ok_head Colouring.fits_step hz hz'
      rw [hu] at this
      exact (Option.some_injective _ this).symm)
    obtain ⟨A, y, hA⟩ := hs.1.exists_concat
    have hlast : ∀ {C : List (Colouring m)}, C.getLast? = (x' :: s').getLast? →
        (C ++ (x' :: s').reverse.tail).getLast? = some x' := fun {C} hC => by
      obtain ⟨C, rfl⟩ := List.getLast?_eq_some_iff.1 (hC.trans (by simp [hA] : _ = some y))
      have : C ++ [y] ++ (x' :: s').reverse.tail = C ++ (x' :: s').reverse := by simp [hA]
      rw [this, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_reverse]
      rfl
    obtain ⟨b₀, hb₀, e₀⟩ := (hfam o _ (ho ▸ rfl) (by rw [ho]; exact hlast rfl)).1 hR
    obtain ⟨b, hb, e₁⟩ := (hfam o _ (ho ▸ rfl) (by rw [ho]; exact hlast hst')).2 hR'
    have hrev : (rowPath b₀.1 (p ++ w) 0).reverse = rowPath b₀.1 (p ++ w) 0 := by
      rw [e₀, hA]
      simp
    rw [rowPath_append_tail hG₀] at e₀
    rw [rowPath_append_tail hG'] at e₁
    obtain ⟨h₀, h₀'⟩ := List.append_inj e₀ (by rw [length_rowPath, hs.1.length_eq])
    obtain ⟨h₁, h₁'⟩ := List.append_inj e₁ (by rw [length_rowPath, ht.1.length_eq])
    refine ⟨b₀, ⟨⟨o, hb₀⟩, hrev⟩, b, h₀, h₁, isOutside_of_rowPath_eq hG₀ hG' hpq
      (hb₀.trans_symm hb) ?_⟩
    have e := rowPath_eq_cons hG' b
    rw [← hpq] at e h₁'
    rw [e, rowPath_eq_cons hG₀ b₀, h₀', h₁']
    refine congrArg (· :: _) (Option.some_injective _ ?_)
    rw [← (ends_rowPath hG.shows b₀).2, h₀, ← hst', ← h₁, (ends_rowPath hG.showsTop b).2, hpq]
  intro K _ θ φ hφθ h0 hX R d F f hR hF
  obtain ⟨g, hg⟩ := exists_gauge 2
  have hφ : φ (X 0) ≠ φ (X 1) := fun h => zero_ne_one (injective_of_transcendental h0 hX h)
  have hx : dotVar φ false ≠ dotVar φ true := dotVar_ne hφ
  have hx' : dotVar φ false + dotVar φ true = 0 := by
    rw [dotVar, dotVar, ← neg_add]
    exact neg_eq_zero.2 h0
  have hr : (List.replicate (p ++ w).length (none : Option (Rung m))).reduceOption = [] := by simp
  have hl₁ : (p ++ w).length = (q ++ w).length := by simp [hpq]
  have hl₂ : w.length ≤ (p ++ w).length := by simp
  obtain ⟨ψ, hψ⟩ := hL _ (p ++ w) O G₀ hr (by rw [List.reduceOption_append, hw]) (by simp) (by
    rw [List.length_replicate]
    exact (le_max_left _ _).trans (hn.trans hl₂)) hO₀ hG₀ (by rwa [List.length_replicate])
  choose χ hχ using fun i => hL' i (q ++ w) _ G O (by rw [List.reduceOption_append, hw]) hr
    (by simp [hpq]) ((Finset.le_sup (f := L') (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans (hn.trans (hl₂.trans hl₁.le)))) hG' hO₀
        (hl₁ ▸ fun i j hij => (hO₂ i j hij).symm)
  refine compositeValues_induction (P := fun F _ => ∃ σ : Fin n → SymPoly 2 ℤ,
    ∀ b₀ ∈ {b : HeightFamily G₀ 2 | (∃ o : HeightFamily O 2, IsOutside m (p ++ w).length o.1 b.1) ∧
      (rowPath b.1 (p ++ w) 0).reverse = rowPath b.1 (p ++ w) 0}, ∀ b : HeightFamily G 2,
      IsOutside m p.length b₀.1 b.1 → moveHom φ F (Pi.single b.1 1) b₀.1 =
        ∑ i, φ (σ i).1 * cellMatrix φ p q G₀ G (e i) b₀ b) (fun l T d' s k hT _ _ => ?_) ?_ ?_ ?_ hF
  · obtain ⟨D, hD⟩ := hT.exists_foam
    have hV : ∀ b₀ b, foamEntry φ D b₀ b ≠ 0 → IsOutside m p.length b₀.1 b.1 := fun b₀ b hne => by
      have e := hT.foamEntry_eq hφ hg hD b₀ b
      have hout : ∀ x {z : ℤ × ℤ}, z ∉ R → b.1 x z = b₀.1 x z := fun x z hz =>
        hT.eq_of_moveHom_ne_zero (right_ne_zero_of_mul
          (e ▸ mul_ne_zero (hg.isSpecialUnit (injective_of_ne hφ) b).2 hne)) x hz
      intro x i j hij
      by_cases hz : (i, j) ∈ R
      swap
      · exact hout x hz
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hR _ hz
      simp only at h₁ h₂ h₃ h₄
      have path (f : ℤ → ℤ × ℤ) (hf : ∀ k, IsNearBrick (f (k + 1)) (f k)) {s t : ℤ} (hst : s ≤ t)
          (h : ∀ k, s ≤ k → k ≤ t → G₀ (f k) = G₀ (f s) ∧ G (f k) = G (f s)) :
          b.1 x (f t) = b₀.1 x (f t) ↔ b.1 x (f s) = b₀.1 x (f s) := by
        rw [AllWebs.family_eq_of_path b x f hf (fun k hk hk' => (h k hk hk').2) hst le_rfl,
          AllWebs.family_eq_of_path b₀ x f hf (fun k hk hk' => (h k hk hk').1) hst le_rfl]
      by_cases hi : i ≤ 0
      · rw [AllWebs.family_eq_zero (fun i j h => (left i j h).2) b x hi,
          AllWebs.family_eq_zero (fun i j h => (left i j h).1) b₀ x hi]
      by_cases hi' : m ≤ i
      · have hr := fun k (h : i ≤ k) (h' : k ≤ m + N) =>
          right k j (by omega) h' (by omega) (by simp; omega)
        have hr' := hr i le_rfl h₂.le
        exact (path (fun k => (k, j)) (fun k => by simp [IsNearBrick]) h₂.le fun k h h' =>
          ⟨(hr k h h').1.trans hr'.1.symm, (hr k h h').2.trans hr'.2.symm⟩).1
            (hout x fun h => lt_irrefl _ (hR _ h).2.1)
      have column {s t : ℤ} (hst : s ≤ t) (h : ∀ k, s ≤ k → k ≤ t → G₀ (i, k) = G₀ (i, s))
          (hst' : t ≤ 0 ∨ p.length ≤ s) :=
        path (fun k => (i, k)) (fun k => by simp [IsNearBrick]) hst fun k hk hk' => ⟨h k hk hk', by
          rw [hG.agree _ _ (by omega), hG.agree _ _ (by omega), h k hk hk']⟩
      by_cases hj : j ≤ 0
      · have hc := fun k (h : -(a : ℤ) ≤ k) (h' : k ≤ j) =>
          hG.above i k (by omega) (by omega) h (by omega)
        exact (column h₃.le (fun k h h' => (hc k h h').trans (hc _ le_rfl h₃.le).symm)
          (.inl hj)).2 (hout x fun h => lt_irrefl _ (hR _ h).2.2.1)
      · have hc := fun k (h : j ≤ k) (h' : k ≤ p.length + a) =>
          hG.below i k (by omega) (by omega) (by omega) h'
        exact (column h₄.le (fun k h h' => (hc k h h').trans (hc _ le_rfl h₄.le).symm)
          (.inr (by omega))).1 (hout x fun h => lt_irrefl _ (hR _ h).2.2.2)
    obtain ⟨σ, hσ⟩ := exists_coefficients hφθ h0 hX hg hO hr hO₀ hpq hG.shows hG.showsTop hG₀ hG'
      (by simp [hw, revWord]) (fun o t ht h₁ h₂ => (hfam o t h₁ h₂).1 ht) hψ hrev hχ (hdual hx hx')
      hV
    refine ⟨fun i => s * σ i, fun b₀ ⟨⟨o, ho⟩, hpal⟩ b hb => ?_⟩
    have hu := hg.isSpecialUnit (injective_of_ne hφ) b₀
    refine mul_left_cancel₀ hu.2 ?_
    rw [moveHom_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm,
      ← hT.foamEntry_eq hφ hg hD, hσ o b₀ b ho hb hpal, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e₁ := cellEntry_eq hφ hg (e i) p q b₀ b
    have e₂ : φ (s * σ i).1 = φ s.1 * φ (σ i).1 := map_mul φ s.1 (σ i).1
    rw [e₂]
    linear_combination φ s.1 * φ (σ i).1 * e₁
  · exact ⟨0, fun b₀ _ b _ => by simp⟩
  · rintro F - F' - ⟨σ, hσ⟩ ⟨σ', hσ'⟩
    refine ⟨fun i => σ i + σ' i, fun b₀ h₀ b hb => ?_⟩
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hσ b₀ h₀ b hb, hσ' b₀ h₀ b hb,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, ← map_add]
    rfl
  · rintro a F - ⟨σ, hσ⟩
    refine ⟨fun i => a • σ i, fun b₀ h₀ b hb => ?_⟩
    rw [map_zsmul, LinearMap.smul_apply, Pi.smul_apply, hσ b₀ h₀ b hb, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_mul_assoc, ← map_zsmul]
    rfl

end FoamCat.Sl2

end
