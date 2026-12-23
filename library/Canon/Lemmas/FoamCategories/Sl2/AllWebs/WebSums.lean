/-
Webs as sums of shifts of ladders.
-/
import Canon.Lemmas.FoamCategories.PresentedFunctor.SumsOfShifts
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.CompositeCells
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.RepeatedLevels
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Structure
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.WordWebs
import Canon.Lemmas.FoamCategories.Sl2.Webs.SumsOfLadders
import Canon.Lemmas.FoamCategories.Sl2.Webs.Transfer

/-!
# Webs as sums of shifts of ladders

In the 2-category of all webs and foams every web is the direct sum of shifts of a ladder. The web
is drawn in closed webs, where it is such a sum by the operators of foams, and these foams are
combinations of elementary foams between the words of rows.

* `FoamCat.Sl2.AllWebs.exists_orthogonal_of_isOperatorSum`: from closed webs to the 2-category.
* `FoamCat.Sl2.AllWebs.exists_sumOfLadders`: **webs are sums of shifts of ladders.**
* `FoamCat.Sl2.AllWebs.exists_sum_mul_sub_one_mem`: the identity of a web in terms of foams.
-/

open CategoryTheory PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {K : Type} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {m N : ℕ} {ℓ ℓ' : Labels m}
  {W W' V : ℤ × ℤ → ℤ} {z : Option Level} {w w' : List Row} {b : Fin 2 → ℤ × ℤ → ℤ}
  {b₀ : Fin 2 → ℤ × ℤ →₀ ℤ}

/-- A combination that multiplies the functions of pairs by a number does so with colourings. -/
theorem Represents.evaluation_eq {F : FreeAlgebra (SymPoly 2 ℤ) Move} {σ : Cell}
    (h : Represents φ N W W' F σ) (hb : Colours W b) (hs : IsSeen N b b₀) {n : K}
    (hF : ∀ v, moveHom φ F v b₀ = n * v b₀) :
    evaluation (fun x => φ (X x)) σ (single (levels N b) 1) = n • single (levels N b) 1 := by
  classical
  refine Finsupp.ext fun s => ?_
  have hlc : ∀ c : List Pair →₀ K,
      Finsupp.linearCombination K (fun t => if t = s then (1 : K) else 0) c = c s := fun c => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, eq_comm]
  have := h b b₀ hb hs
    (fun b' => if levels N (fun x q => b x q + (b' x q - b₀ x q)) = s then 1 else 0)
    (fun t => if t = s then 1 else 0) fun δ _ => by simp
  rw [hF, hlc] at this
  rw [← this, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
  simp

/-- A combination that keeps a colouring, less the identity. -/
theorem evaluation_sub_one_eq_zero_iff {y : Fin 2 → K} {σ : Cell} {s : List Pair} :
    evaluation y (σ - 1) (single s 1) = 0 ↔ evaluation y σ (single s 1) = single s 1 := by
  rw [evaluation, map_sub, LinearMap.sub_apply, pathOp_one, LinearMap.id_apply, sub_eq_zero,
    ← evaluation]

/-- Sums. -/
theorem represents_sum {ι : Type} [Fintype ι] {F : ι → FreeAlgebra (SymPoly 2 ℤ) Move}
    {σ : ι → Cell} (h : ∀ i, Represents φ N W W' (F i) (σ i)) :
    Represents φ N W W' (∑ i, F i) (∑ i, σ i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using represents_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

/-- A colouring of a web is seen in its closures. -/
theorem Colours.coloursOn (hb : Colours W b) (n : ℕ) : ColoursOn n W b :=
  ⟨⟨0, fun p _ => by rw [hb.1, zero_add]⟩, fun x s _ _ => hb.2 x _ _ (isNearBrick_of_segment s)⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → ℤ}

/-- **From closed webs to words of rows**: a web that is a sum of shifts of another one by the
operators of foams is so by combinations of foams between the words of the two webs. -/
theorem exists_cells_of_isOperatorSum (hφ : φ (X 0) ≠ φ (X 1)) (hx : φ (X 0) + φ (X 1) = 0)
    (hW : IsWeb ℓ ℓ' W) (hV : IsWeb ℓ ℓ' V) (h : IsOperatorSum φ W V t) :
    ∃ r, ∀ N ≥ r, ∀ {z : Option Level} {w w' : List Row}, IsWord N W z w → IsWord N V z w' →
      ∃ σ τ : ι → Cell, (∀ i, σ i ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z w w' ∧
        σ i ∈ PreCell.homogeneousPart ℤ Gen.degree (t i) ∧
        τ i ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z w' w ∧
        τ i ∈ PreCell.homogeneousPart ℤ Gen.degree (-t i)) ∧
      (∀ b, Colours W b → evaluation (fun x => φ (X x)) (∑ i, σ i * τ i) (single (levels N b) 1) =
        single (levels N b) 1) ∧
      ∀ i j b, Colours V b → evaluation (fun x => φ (X x)) (τ i * σ j) (single (levels N b) 1) =
        if i = j then single (levels N b) 1 else 0 := by
  obtain ⟨N₀, F, G, hN₀, h⟩ := h
  obtain ⟨r, hr⟩ := hW.exists_evenClosure
  obtain ⟨r', hr'⟩ := hV.exists_evenClosure
  refine ⟨max N₀ (max r r'), fun N hN z w w' hw hw' => ?_⟩
  have hN' : box (N₀ + 1) ⊆ box (N + 1) := box_mono (by omega)
  have hN'' : box N₀ ⊆ box N := box_mono (by omega)
  obtain ⟨H, hb, hH, hext⟩ := hr (N + 1) (by omega)
  obtain ⟨H', hH'⟩ := exists_replaced H hN₀
  obtain ⟨hFG, h₁, -⟩ := h H H' 1 hb (fun p hp => hH p (hN' hp)) hH'
  choose σ hσ hdσ hrσ using fun i => exists_represents hφ hx hH hH' hw hw'
    (compositeValues_mono hN'' (hFG i).1.choose_spec)
  choose τ hτ hdτ hrτ using fun i => exists_represents (k := 1) hφ hx
    (fun p hp => by rw [hH', hH p hp]; ring) (fun p => by rw [hH']; ring) hw' hw
    (compositeValues_mono hN'' (hFG i).2.choose_spec)
  refine ⟨σ, τ, fun i => ⟨hσ i, hdσ i, hτ i, hdτ i⟩, fun b hb => ?_, fun i j b hb => ?_⟩
  · obtain ⟨b₀, d, hd, hb₀⟩ := hext b (hb.coloursOn _)
    have := (represents_sum fun i => (hrσ i).mul (hrτ i)).evaluation_eq hb (b₀ := b₀.1)
      ⟨d, hd, hb₀⟩ (n := 1) fun v => by rw [h₁, one_mul]
    rwa [one_smul] at this
  · obtain ⟨H₁, hb₁, hH₁, hext⟩ := hr' (N + 1) (by omega)
    have hVW : ∀ p ∉ box N₀, W p = V p := fun p hp => (hN₀ p hp).symm
    obtain ⟨H₂, hH₂⟩ := exists_replaced H₁ hVW
    obtain ⟨-, -, h₂⟩ := h H₂ H₁ 1
      (hW.isPlaneWeb.isBounded hVW hb₁ (fun p hp => hH₁ p (hN' hp)) hH₂)
      (fun p hp => by rw [hH₂, hH₁ p (hN' hp)]; ring) fun p => by rw [hH₂]; ring
    obtain ⟨b₀, d, hd, hb₀⟩ := hext b (hb.coloursOn _)
    have := ((hrτ i).mul (hrσ j)).evaluation_eq hb (b₀ := b₀.1) ⟨d, hd, hb₀⟩
      (n := if i = j then 1 else 0) fun v => by rw [h₂, ite_mul, one_mul, zero_mul]
    rwa [ite_smul, one_smul, zero_smul] at this

/-! ### In the 2-category of all webs -/

section Bicategory

attribute [local instance] InducedLinear.homPreadditive AllWebs.grading

open Bicategory Grading
open FurtherTheory.PresentedBaseChange

variable {Z : Prop} {k : Type} [CommRing k] {x y : AllWebs m Z k}

/-- Sums of classes. -/
theorem sum_mk {κ : Type} {u v : List Row} (s : Finset κ) (a : κ → Cell k)
    (h : ∀ i, a i ∈ cells k Row.act Gen.reg Gen.dom Gen.cod z u v) :
    ∑ i ∈ s, Hom₂.mk (relations Z) (a i) (h i) =
      Hom₂.mk (relations Z) (∑ i ∈ s, a i) (sum_mem fun i _ => h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ← Hom₂.mk_add]
    exact Hom₂.mk_congr (Finset.sum_insert hi).symm

/-- Combinations of foams with integral coefficients, whose composites evaluate to the identity and
to zero, are 2-morphisms with such composites. -/
theorem exists_orthogonal {f g : x ⟶ y} {σ τ : ι → Cell}
    (hσ : ∀ i, σ i ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (Option.map labelLevel x)
      g.hom.1 f.hom.1 ∧ σ i ∈ PreCell.homogeneousPart ℤ Gen.degree (t i))
    (hτ : ∀ i, τ i ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (Option.map labelLevel x)
      f.hom.1 g.hom.1 ∧ τ i ∈ PreCell.homogeneousPart ℤ Gen.degree (-t i))
    (h₁ : ∀ s, IsPath fits rowStep (Option.map labelLevel x) g.hom.1 s →
      evaluation oppositeVars (∑ i, σ i * τ i) (single s 1) = single s 1)
    (h₂ : ∀ i j s, IsPath fits rowStep (Option.map labelLevel x) f.hom.1 s →
      evaluation oppositeVars (τ i * σ j) (single s 1) = if i = j then single s 1 else 0) :
    ∃ (P : ι → (g ⟶ f)) (Q : ι → (f ⟶ g)), (∀ i, P i ∈ deg g f (t i)) ∧
      (∀ i, Q i ∈ deg f g (-t i)) ∧ ∑ i, P i ≫ Q i = 𝟙 g ∧
        ∀ i j, Q i ≫ P j = if i = j then 𝟙 f else 0 := by
  have key : ∀ {z : Option Level} {u v : List Row} {ρ : Cell} {d : ℤ},
      ρ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z u v →
      ρ ∈ PreCell.homogeneousPart ℤ Gen.degree d →
      (∀ s, IsPath fits rowStep z u s → evaluation oppositeVars ρ (single s 1) = 0) →
      toRing k ρ ∈ ideal k Row.act Gen.reg Gen.dom Gen.cod (relations Z) z u v :=
    fun hρ hd h => mem_ideal_of_mem (.inl ⟨_, hρ, ⟨_, hd⟩, h, rfl⟩) (toRing_mem_cells hρ)
  refine ⟨fun i => ⟨Hom₂.mk (relations Z) (toRing k (σ i)) (toRing_mem_cells (hσ i).1)⟩,
    fun i => ⟨Hom₂.mk (relations Z) (toRing k (τ i)) (toRing_mem_cells (hτ i).1)⟩,
    fun i => mem_deg_iff.2 ⟨_, _, toRing_mem_homogeneousPart (hσ i).2, rfl⟩,
    fun i => mem_deg_iff.2 ⟨_, _, toRing_mem_homogeneousPart (hτ i).2, rfl⟩, ?_, fun i j => ?_⟩
  · refine InducedBicategory.hom₂_ext ((map_sum (InducedLinear.homAddEquiv g g) _ _).trans
      ((sum_mk _ (fun i => toRing k (σ i) * toRing k (τ i)) fun i => mul_mem_cells
        (toRing_mem_cells (hσ i).1) (toRing_mem_cells (hτ i).1)).trans (Hom₂.mk_eq_mk_iff.2 ?_)))
    have := key (ρ := ∑ i, σ i * τ i - 1)
      (sub_mem (sum_mem fun i _ => mul_mem_cells (hσ i).1 (hτ i).1) (one_mem_cells _ _))
      (sub_mem (sum_mem fun i _ => mem_homogeneousPart_of_eq
        (mul_mem_homogeneousPart (hσ i).2 (hτ i).2) (add_neg_cancel _)) one_mem_homogeneousPart)
      fun s hs => evaluation_sub_one_eq_zero_iff.2 (h₁ s hs)
    simpa only [map_sub, map_sum, map_mul, map_one] using this
  · have hcells := mul_mem_cells (hτ i).1 (hσ j).1
    have hd := mul_mem_homogeneousPart (hτ i).2 (hσ j).2
    split_ifs with h
    · subst h
      refine InducedBicategory.hom₂_ext (Hom₂.mk_eq_mk_iff.2 ?_)
      have := key (sub_mem hcells (one_mem_cells _ _)) (sub_mem
        (mem_homogeneousPart_of_eq hd (neg_add_cancel _)) one_mem_homogeneousPart)
        fun s hs => evaluation_sub_one_eq_zero_iff.2 ((h₂ i i s hs).trans (if_pos rfl))
      simpa only [map_sub, map_mul, map_one] using this
    · refine InducedBicategory.hom₂_ext (Hom₂.mk_eq_zero_iff.2 ?_)
      have := key hcells hd fun s hs => (h₂ i j s hs).trans (if_neg h)
      simpa only [map_mul] using this

/-- Webs that differ by repeated levels are isomorphic by foams of degree zero. -/
theorem exists_iso_of_filter_eq {f g : x ⟶ y}
    (h : f.hom.1.filter (· ≠ 0) = g.hom.1.filter (· ≠ 0)) :
    ∃ e : f ≅ g, e.hom ∈ deg f g 0 ∧ e.inv ∈ deg g f 0 := by
  obtain ⟨σ, hσ, τ, hτ, hdσ, hdτ, h₁, h₂⟩ :=
    exists_inverse_of_filter_eq Z k (Option.map labelLevel x) h
  exact ⟨⟨⟨Hom₂.mk (relations Z) σ hσ⟩, ⟨Hom₂.mk (relations Z) τ hτ⟩,
    InducedBicategory.hom₂_ext (Hom₂.mk_eq_mk_iff.2 h₁),
    InducedBicategory.hom₂_ext (Hom₂.mk_eq_mk_iff.2 h₂)⟩,
    mem_deg_iff.2 ⟨σ, hσ, hdσ, rfl⟩, mem_deg_iff.2 ⟨τ, hτ, hdτ, rfl⟩⟩

/-- The words of a web with straight ends. -/
theorem isWord_of_straight {z : Option Level} {w : List Row} {N : ℕ} (hW : IsPlaneWeb W)
    (hz : z = some (labelLevel ℓ))
    (hs : ∀ p ∉ box N, W p = labelSum (if p.2 < 0 then ℓ' else ℓ) p.1.toNat)
    (hw : HasRows W (-(N + 1 : ℤ)) w) (hlen : w.length = 2 * N + 2) :
    IsWord N W z w ∧ wordAct Row.act w z = some (labelLevel ℓ') ∧
      ∀ s, IsPath fits rowStep z w s → ∃ b, Colours W b ∧ s = levels N b := by
  have hN : ∀ i j : ℤ, N < |j| → (i, j) ∉ box N := fun i j h hp => absurd hp.2 (not_le.2 h)
  have hlevel : z = some fun i => W (i, (N : ℤ) + 1) :=
    hz.trans (congrArg some (funext fun i => by
      rw [hs _ (hN i _ (by rw [abs_of_nonneg (by omega)]; omega)), if_neg (by dsimp only; omega)]
      rfl))
  have e : -(N + 1 : ℤ) + w.length = N + 1 := by omega
  refine ⟨⟨hw, hlen, hlevel⟩, ?_, fun s h => ?_⟩
  · have := hw.wordAct_eq hW
    rw [e, ← hlevel] at this
    refine this.trans (congrArg some (funext fun i => ?_))
    rw [hs _ (hN i _ (by rw [abs_of_nonpos (by omega)]; omega)), if_pos (by dsimp only; omega)]
    rfl
  have h₁ : ∀ i j : ℤ, j ≤ -(N + 1) → W (i, j) = W (i, -(N + 1)) := fun i j hj => by
    rw [hs _ (hN i j (by rw [abs_of_nonpos (by omega)]; omega)),
      hs _ (hN i _ (by rw [abs_of_nonpos (by omega)]; omega)), if_pos (by dsimp only; omega),
      if_pos (by dsimp only; omega)]
  have h₂ : ∀ i j : ℤ, N + 1 ≤ j → W (i, j) = W (i, N + 1) := fun i j hj => by
    rw [hs _ (hN i j (by rw [abs_of_nonneg (by omega)]; omega)),
      hs _ (hN i _ (by rw [abs_of_nonneg (by omega)]; omega)), if_neg (by dsimp only; omega),
      if_neg (by dsimp only; omega)]
  obtain ⟨b, hb, rfl⟩ := exists_colours hw h₁ (by rwa [e]) (s := s) (by rwa [e, ← hlevel])
  exact ⟨b, hb, by rw [hlen]⟩

/-- The two opposite variables are different. -/
theorem ne_and_add_eq_zero {φ : MvPolynomial (Fin 2) ℤ →+* RatFunc ℚ}
    (hφ : (fun i => φ (X i)) = oppositeVars) : φ (X 0) ≠ φ (X 1) ∧ φ (X 0) + φ (X 1) = 0 := by
  have h₀ : φ (X 0) = RatFunc.X := congrFun hφ 0
  have h₁ : φ (X 1) = -RatFunc.X := congrFun hφ 1
  rw [h₀, h₁]
  exact ⟨self_ne_neg.2 RatFunc.X_ne_zero, add_neg_cancel _⟩

/-- **From closed webs to the 2-category**: a web that is a sum of shifts of a ladder by the
operators of foams is so by 2-morphisms. -/
theorem exists_orthogonal_of_isOperatorSum {φ : MvPolynomial (Fin 2) ℤ →+* RatFunc ℚ}
    (hφ : (fun i => φ (X i)) = oppositeVars) (hx : x = some ℓ) (hy : y = some ℓ') {f g : x ⟶ y}
    {v : List (Rung m)} (hv : wordAct Rung.act v (some ℓ) = some ℓ')
    (hf : f.hom.1 = v.map rungRow)
    (h : IsOperatorSum φ (height (labelLevel ℓ) g.hom.1) (ladderWeb ℓ (v.map some)) t) :
    ∃ (P : ι → (g ⟶ f)) (Q : ι → (f ⟶ g)), (∀ i, P i ∈ deg g f (t i)) ∧
      (∀ i, Q i ∈ deg f g (-t i)) ∧ ∑ i, P i ≫ Q i = 𝟙 g ∧
        ∀ i j, Q i ≫ P j = if i = j then 𝟙 f else 0 := by
  have hx : Option.map labelLevel x = some (labelLevel ℓ) := by rw [hx, Option.map_some]
  have hy : Option.map labelLevel y = some (labelLevel ℓ') := by rw [hy, Option.map_some]
  have hom : ∀ {u : List Row}, wordAct Row.act u (Option.map labelLevel x) = some (labelLevel ℓ') →
      ∃ f : x ⟶ y, f.hom.1 = u := fun h => ⟨InducedBicategory.mkHom ⟨_, h.trans hy.symm⟩, rfl⟩
  -- the webs and their words in a large square
  obtain ⟨hW, r₁, hr₁⟩ := isWeb_height
    ((congrArg (wordAct Row.act g.hom.1) hx.symm).trans (g.hom.2.trans hy))
  obtain ⟨hV, r₂, hr₂⟩ := isWeb_ladderWeb (w := v.map some) (ℓ := ℓ) (ℓ' := ℓ')
    (by rwa [reduceOption_map_some])
  obtain ⟨hne, h0⟩ := ne_and_add_eq_zero hφ
  obtain ⟨r₃, hr₃⟩ := exists_cells_of_isOperatorSum hne h0 hW hV h
  obtain ⟨N, hN⟩ : ∃ N, N = max r₁ (max r₂ r₃) := ⟨_, rfl⟩
  obtain ⟨hs, p, q, hlen, hrows⟩ := hr₁ N (by omega)
  obtain ⟨hs', p', q', hlen', hrows'⟩ := hr₂ N (by omega)
  obtain ⟨hw, hact, hpath⟩ := isWord_of_straight hW.isPlaneWeb hx hs hrows (by
    simpa [add_assoc] using hlen)
  obtain ⟨hw', hact', hpath'⟩ := isWord_of_straight hV.isPlaneWeb hx hs' hrows' (by
    simpa [add_assoc] using hlen')
  obtain ⟨σ, τ, hστ, hone, hδ⟩ := hr₃ N (by omega) hw hw'
  rw [hφ] at hone hδ
  -- the 1-morphisms
  obtain ⟨g', hg'⟩ := hom hact
  obtain ⟨f', hf'⟩ := hom hact'
  have hfilter : ∀ (u : List Row) (p q : ℕ),
      (List.replicate p 0 ++ u ++ List.replicate q 0).filter (· ≠ 0) = u.filter (· ≠ 0) :=
    fun u p q => by simp
  obtain ⟨A, hA, hA'⟩ := exists_iso_of_filter_eq (f := g) (g := g') (by rw [hg', hfilter])
  obtain ⟨B, hB, hB'⟩ := exists_iso_of_filter_eq (f := f') (g := f) (by
    rw [hf', hf, hfilter, List.map_map]
    rfl)
  obtain ⟨P, Q, hP, hQ, h₁, h₂⟩ := exists_orthogonal (f := f') (g := g') (t := t) (σ := σ) (τ := τ)
    (fun i => ⟨by rw [hg', hf']; exact (hστ i).1, (hστ i).2.1⟩)
    (fun i => ⟨by rw [hg', hf']; exact (hστ i).2.2.1, (hστ i).2.2.2⟩)
    (fun s h => by
      rw [hg'] at h
      obtain ⟨b, hb, rfl⟩ := hpath s h
      exact hone b hb)
    (fun i j s h => by
      rw [hf'] at h
      obtain ⟨b, hb, rfl⟩ := hpath' s h
      exact hδ i j b hb)
  refine ⟨fun i => A.hom ≫ P i ≫ B.hom, fun i => B.inv ≫ Q i ≫ A.inv,
    fun i => mem_of_eq (by simp) (comp_mem hA (comp_mem (hP i) hB)),
    fun i => mem_of_eq (by simp) (comp_mem hB' (comp_mem (hQ i) hA')), ?_, fun i j => ?_⟩
  · have : ∀ i, (A.hom ≫ P i ≫ B.hom) ≫ B.inv ≫ Q i ≫ A.inv = A.hom ≫ (P i ≫ Q i) ≫ A.inv :=
      fun i => by simp
    simp only [this, ← Preadditive.comp_sum, ← Preadditive.sum_comp, h₁, Category.id_comp,
      Iso.hom_inv_id]
  · have : (B.inv ≫ Q i ≫ A.inv) ≫ A.hom ≫ P j ≫ B.hom = B.inv ≫ (Q i ≫ P j) ≫ B.hom := by simp
    rw [this, h₂]
    split_ifs
    · simp
    · rw [Limits.zero_comp, Limits.comp_zero]

/-- **Every web is the direct sum of shifts of a ladder** in the 2-category of all webs and
foams. -/
theorem exists_sumOfLadders (hy : y ≠ none) (g : x ⟶ y) :
    ∃ (n : ℕ) (f : Fin n → (x ⟶ y)) (t : Fin n → ℤ),
      (∀ i, ∃ w : List (Rung m), wordAct Rung.act w x = y ∧ (f i).hom.1 = w.map rungRow) ∧
      Nonempty (Shifted.oneSum (a := FormalSums.of ⟨x⟩) (b := FormalSums.of ⟨y⟩)
        (Shifted.shift g 0) ≅ ⟨Fin n, fun i => Shifted.Hom.mk (f i) (t i)⟩) := by
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', y = some ℓ' := Option.ne_none_iff_exists'.1 hy
  have hy : Option.map labelLevel y = some (labelLevel ℓ') := by rw [hℓ', Option.map_some]
  obtain ⟨u, hu, hg⟩ : ∃ u, u = g.hom.1 ∧
      wordAct Row.act u (Option.map labelLevel x) = some (labelLevel ℓ') :=
    ⟨_, rfl, g.hom.2.trans hy⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, x = some ℓ := Option.ne_none_iff_exists'.1 fun h => by
    have : ∀ u, wordAct Row.act u none = none := fun u => by
      induction u with
      | nil => rfl
      | cons r u ih => rw [wordAct_cons, ih, Row.act]
    rw [show Option.map labelLevel x = none by rw [h, Option.map_none], this] at hg
    cases hg
  have hx : Option.map labelLevel x = some (labelLevel ℓ) := by rw [hℓ, Option.map_some]
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Fin 2) ℤ →+* RatFunc ℚ, (fun i => φ (X i)) = oppositeVars :=
    ⟨MvPolynomial.eval₂Hom (Int.castRingHom _) oppositeVars,
      funext fun i => MvPolynomial.eval₂Hom_X' _ _ i⟩
  obtain ⟨hne, h0⟩ := ne_and_add_eq_zero hφ
  obtain ⟨hW, -⟩ := isWeb_height (u := u) (by rwa [hx] at hg)
  obtain ⟨v, n, hv, hn⟩ := hW.exists_stripMultiple hne h0
  obtain ⟨ι, _, _, t, -, ht⟩ := exists_isOperatorSum (ℓ := ℓ) (ℓ' := ℓ') hne n
  let f : x ⟶ y := InducedBicategory.mkHom
    ⟨v.map rungRow, (by rw [hx, wordAct_map_rungRow hv] : _ = _).trans hy.symm⟩
  obtain ⟨P, Q, hP, hQ, h₁, h₂⟩ :=
    exists_orthogonal_of_isOperatorSum hφ hℓ hℓ' (f := f) (g := g) hv rfl (hu ▸ ht hW hn)
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun _ => f, fun i => -t (e.symm i),
    fun _ => ⟨v, by rw [hℓ, hℓ', hv], rfl⟩,
    nonempty_iso_sumOfShifts _ (fun i => P (e.symm i)) (fun i => Q (e.symm i))
      (fun i => mem_of_eq (by simp) (hP _)) (fun i => mem_of_eq (by simp) (hQ _))
      ((e.symm.sum_comp fun i => P i ≫ Q i).trans h₁) fun i j => ?_⟩
  rw [h₂]
  simp only [e.symm.injective.eq_iff]

/-- The identity of a web is a sum of composites of foams through ladders. -/
theorem exists_sum_mul_sub_one_mem (hy : y ≠ none) (f : x ⟶ y) :
    ∃ (n : ℕ) (w : Fin n → List (Rung m)) (σ τ : Fin n → Cell k), (∀ i,
      wordAct Rung.act (w i) x = y ∧
      σ i ∈ cells k Row.act Gen.reg Gen.dom Gen.cod (Option.map labelLevel x) f.hom.1
        ((w i).map rungRow) ∧
      τ i ∈ cells k Row.act Gen.reg Gen.dom Gen.cod (Option.map labelLevel x) ((w i).map rungRow)
        f.hom.1) ∧
      ∑ i, σ i * τ i - 1 ∈ ideal k Row.act Gen.reg Gen.dom Gen.cod (relations Z)
        (Option.map labelLevel x) f.hom.1 f.hom.1 := by
  obtain ⟨n, g, t, hg, ⟨e⟩⟩ := exists_sumOfLadders hy f
  obtain ⟨P, Q, h⟩ := exists_sum_comp_eq_id e
  choose w hw hg using hg
  choose σ hσ hP using fun i => Hom₂.exists_mk (P i).hom
  choose τ hτ hQ using fun i => Hom₂.exists_mk (Q i).hom
  refine ⟨n, w, σ, τ, fun i => ⟨hw i, hg i ▸ hσ i, hg i ▸ hτ i⟩, ?_⟩
  refine Hom₂.mk_eq_mk_iff.1 ((sum_mk _ (fun i => σ i * τ i) fun i =>
    mul_mem_cells (hσ i) (hτ i)).symm.trans (Eq.trans ?_ (congrArg InducedBicategory.Hom₂.hom h)))
  refine Eq.trans ?_ (map_sum (InducedLinear.homAddEquiv f f) _ _).symm
  exact Finset.sum_congr rfl fun i _ => (congrArg₂ Hom₂.comp (hP i) (hQ i)).symm

end Bicategory

end FoamCat.Sl2.AllWebs
