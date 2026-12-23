/-
Lifts to the nerve of a 2-group and classes pulled back from its categorical group.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.CochainDescent
import Canon.TensorCat.Picard.KInvariantPullback

/-!
# Maps lift exactly when the pulled-back class vanishes

Let a 2-group `S` of bimodule categories lie over a categorical group `K`, with objects, products
and associativity isomorphisms over the simplices of `K`. On the 3-simplices of `S` let a function
grow with the associativity isomorphism and have a coboundary that comes from `K`. Then a map from
a simplicial set to the nerve of `K` lifts to the nerve of `S` exactly when the cocycle becomes a
coboundary there.

* `TensorCat.BimodClass.exists_lift`: a map lifts when the pulled-back cocycle is a coboundary.
* `TensorCat.BimodClass.exists_lift_iff`: it does so exactly then.
* `TensorCat.BimodClass.exists_lift_iff_map_eq_zero`: a monoidal functor to `K` lifts exactly when
  the class of the cocycle pulls back to zero.
-/

noncomputable section

namespace TensorCat.BimodClass

open CategoryTheory MonoidalCategory FinBimodCat Opposite

open FurtherTheory

open FurtherTheory.FourthInvariant (Cochain coboundary classifyingSSet classifyingCohomology)

open Simplex (topUnit)

open scoped Simplicial

universe w t v₁ u₁ v₂ u₂ s r

variable {k : Type w} [Field k] [IsAlgClosed k] {C : FinTensorCat.{w, w, w + 1} k}
  [Simple (𝟙_ C.carrier)] {S : BimodClass.{w, w, w + 1, t} k C}
  {K : Type u₁} [Category.{v₁} K] [MonoidalCategory K] [IsCategoricalGroup K] {A : Type s}
  [AddCommGroup A]

/-- The map of four vertices in increasing order. -/
private def quadruple {n : SimplexCategory} {i j l m : Fin (n.len + 1)}
    (h : i ≤ j ∧ j ≤ l ∧ l ≤ m) : ⦋3⦌ ⟶ n :=
  SimplexCategory.Hom.mk ⟨![i, j, l, m], Fin.monotone_iff_le_succ.2 fun a => by
    fin_cases a
    exacts [h.1, h.2.1, h.2.2]⟩

/-- The map of five vertices in increasing order. -/
private def quintuple {n : SimplexCategory} {i j l m o : Fin (n.len + 1)}
    (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ o) : ⦋4⦌ ⟶ n :=
  SimplexCategory.Hom.mk ⟨![i, j, l, m, o], Fin.monotone_iff_le_succ.2 fun a => by
    fin_cases a
    exacts [p, q, r, s]⟩

/-- **A map lifts when the pulled-back cocycle is a coboundary.** -/
theorem exists_lift
    (X : ∀ {n : ℕ}, FourthInvariant.Simplex K (Fin n) → PreSimplex S (Fin n))
    (hX : ∀ {n m : ℕ} (b : FourthInvariant.Simplex K (Fin n)) (f : Fin m →o Fin n),
      X (b.pullback f) = (X b).pullback f)
    (hc : ∀ {n : ℕ} (b : FourthInvariant.Simplex K (Fin n)) {i j l : Fin n} (p : i ≤ j)
      (q : j ≤ l), S.IsComposite ((X b).triangle p q))
    {u : S.Simplex (Fin 4) → A} (φ : Additive kˣ ≃+ A)
    (hu : ∀ x y z, y.toPre = x.toPre.rescale (topUnit z) → u y = u x + φ (.ofMul z))
    {c : Cochain K A 4}
    (hd : ∀ (b : FourthInvariant.Simplex K (Fin 5)) (y : S.Simplex (Fin 5)),
      y.toFrame = (X b).toSimplexFrame → ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • u (y.face i) = c b)
    {Y : SSet.{r}} (g : ∀ {n : SimplexCategory}, Y.obj (op n) →
      FourthInvariant.Simplex K (Fin (n.len + 1)))
    (hg : ∀ {m n : SimplexCategory} (f : m ⟶ n) (y : Y.obj (op n)),
      g (Y.map f.op y) = (g y).pullback f.toOrderHom)
    (w : Y _⦋3⦌ → A)
    (hw : ∀ y : Y _⦋4⦌, ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • w (Y.δ i y) = c (g y)) :
    ∃ l : ∀ {n : SimplexCategory}, Y.obj (op n) → S.Simplex (Fin (n.len + 1)),
      (∀ {m n : SimplexCategory} (f : m ⟶ n) (y : Y.obj (op n)),
        l (Y.map f.op y) = (l y).pullback S f.toOrderHom) ∧
      ∀ {n : SimplexCategory} (y : Y.obj (op n)), (l y).toFrame = (X (g y)).toSimplexFrame := by
  obtain ⟨s, hs⟩ := exists_defect_eq X hX hc φ.toAddMonoidHom hu hd
  let μ (y : Y _⦋3⦌) : kˣ := (φ.symm (w y - s (g y))).toMul
  let β {n : SimplexCategory} (y : Y.obj (op n)) (i j l m : Fin (n.len + 1)) : kˣ :=
    if h : i ≤ j ∧ j ≤ l ∧ l ≤ m then
      μ (Y.map (quadruple h).op y) else 1
  have hμ (y : Y _⦋4⦌) : (X (g y)).defect 0 1 2 3 4 * (μ (Y.δ 1 y) * μ (Y.δ 3 y)) =
      μ (Y.δ 0 y) * μ (Y.δ 2 y) * μ (Y.δ 4 y) := by
    have hv (i : Fin 5) : φ (.ofMul (μ (Y.δ i y))) =
        w (Y.δ i y) - s ((classifyingSSet K).δ i (g y)) := by
      refine (φ.apply_symm_apply _).trans (congrArg (w _ - s ·) ?_)
      exact hg _ y
    refine Additive.ofMul.injective (φ.injective ?_)
    simp only [ofMul_mul, map_add, hv]
    rw [show φ (.ofMul ((X (g y)).defect 0 1 2 3 4)) = c (g y) - coboundary K A 3 s (g y) from
      hs _, ← hw y, show coboundary K A 3 s (g y) =
        ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • s ((classifyingSSet K).δ i (g y)) from rfl]
    simp [Fin.sum_univ_five]
    abel
  have hmap {m n : SimplexCategory} (f : m ⟶ n) (y : Y.obj (op n)) {i j l o : Fin (n.len + 1)}
      (h : i ≤ j ∧ j ≤ l ∧ l ≤ o) (d : ⦋3⦌ ⟶ m) (hd : ∀ a, f (d a) = ![i, j, l, o] a) :
      β y i j l o = μ (Y.map d.op (Y.map f.op y)) := by
    have e : quadruple h = d ≫ f := by
      ext a : 3
      exact (hd a).symm
    rw [show β y i j l o = μ (Y.map (quadruple h).op y) from dif_pos h, e, op_comp, Y.map_comp]
    rfl
  have hβ {n : SimplexCategory} (y : Y.obj (op n)) {i j l m o : Fin (n.len + 1)} (p : i ≤ j)
      (q : j ≤ l) (r : l ≤ m) (s : m ≤ o) : ((X (g y)).rescale (β y)).defect i j l m o = 1 := by
    have h := hμ (Y.map (quintuple p q r s).op y)
    rw [hg, hX, PreSimplex.defect_pullback _ _ (by decide) (by decide) (by decide) (by decide)] at h
    have e {a b c d : Fin (n.len + 1)} (h : a ≤ b ∧ b ≤ c ∧ c ≤ d) (t : Fin 5)
        (ht : ∀ x, ![i, j, l, m, o] (t.succAbove x) = ![a, b, c, d] x) :
        β y a b c d = μ (Y.δ t (Y.map (quintuple p q r s).op y)) :=
      hmap (quintuple p q r s) y h (SimplexCategory.δ t) ht
    rw [PreSimplex.defect_rescale _ _ p q r s,
      e ⟨p.trans q, r, s⟩ 1 fun x => by fin_cases x <;> rfl,
      e ⟨p, q, r.trans s⟩ 3 fun x => by fin_cases x <;> rfl,
      e ⟨q, r, s⟩ 0 fun x => by fin_cases x <;> rfl,
      e ⟨p, q.trans r, s⟩ 2 fun x => by fin_cases x <;> rfl,
      e ⟨p, q, r⟩ 4 fun x => by fin_cases x <;> rfl, ← mul_div_assoc]
    exact div_eq_one.2 h
  refine ⟨fun y => ((X (g y)).rescale (β y)).toSimplex (hc _) (hβ y), fun f y => ?_, fun y => rfl⟩
  refine Simplex.toPre_injective ?_
  change (X (g (Y.map f.op y))).rescale (β (Y.map f.op y)) =
    ((X (g y)).rescale (β y)).pullback f.toOrderHom
  rw [hg, hX]
  refine PreSimplex.ext' rfl fun {i j l m} p q r => heq_of_eq (congrArg (AssocIso.smul · _) ?_)
  refine (dif_pos ⟨p, q, r⟩).trans (hmap f y ⟨f.toOrderHom.monotone p, f.toOrderHom.monotone q,
    f.toOrderHom.monotone r⟩ _ fun a => ?_).symm
  fin_cases a <;> rfl

/-- **Maps lift exactly when the pulled-back cocycle is a coboundary.** Here `p` is the projection
of the simplices of `S` to those of `K`. -/
theorem exists_lift_iff
    (X : ∀ {n : ℕ}, FourthInvariant.Simplex K (Fin n) → PreSimplex S (Fin n))
    (hX : ∀ {n m : ℕ} (b : FourthInvariant.Simplex K (Fin n)) (f : Fin m →o Fin n),
      X (b.pullback f) = (X b).pullback f)
    (hc : ∀ {n : ℕ} (b : FourthInvariant.Simplex K (Fin n)) {i j l : Fin n} (p : i ≤ j)
      (q : j ≤ l), S.IsComposite ((X b).triangle p q))
    (p : ∀ {n : ℕ}, S.Simplex (Fin n) → FourthInvariant.Simplex K (Fin n))
    (hp : ∀ {n : ℕ} (b : FourthInvariant.Simplex K (Fin n)) (y : S.Simplex (Fin n)),
      y.toFrame = (X b).toSimplexFrame → p y = b)
    {u : S.Simplex (Fin 4) → A} (φ : Additive kˣ ≃+ A)
    (hu : ∀ x y z, y.toPre = x.toPre.rescale (topUnit z) → u y = u x + φ (.ofMul z))
    {c : Cochain K A 4}
    (hd : ∀ y : S.Simplex (Fin 5), ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • u (y.face i) = c (p y))
    {Y : SSet.{r}} (g : ∀ {n : SimplexCategory}, Y.obj (op n) →
      FourthInvariant.Simplex K (Fin (n.len + 1)))
    (hg : ∀ {m n : SimplexCategory} (f : m ⟶ n) (y : Y.obj (op n)),
      g (Y.map f.op y) = (g y).pullback f.toOrderHom) :
    (∃ l : ∀ {n : SimplexCategory}, Y.obj (op n) → S.Simplex (Fin (n.len + 1)),
      (∀ {m n : SimplexCategory} (f : m ⟶ n) (y : Y.obj (op n)),
        l (Y.map f.op y) = (l y).pullback S f.toOrderHom) ∧
      ∀ {n : SimplexCategory} (y : Y.obj (op n)), p (l y) = g y) ↔
    ∃ w : Y _⦋3⦌ → A, ∀ y : Y _⦋4⦌,
      ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • w (Y.δ i y) = c (g y) := by
  constructor
  · rintro ⟨l, hl, hlp⟩
    refine ⟨fun y => u (l y), fun y => ?_⟩
    rw [← hlp y, ← hd]
    exact Finset.sum_congr rfl fun i _ => congrArg (_ • u ·) (hl (SimplexCategory.δ i) y)
  · rintro ⟨w, hw⟩
    obtain ⟨l, hl, hlf⟩ := exists_lift X hX hc φ hu (fun b y h => (hd y).trans
      (congrArg c (hp b y h))) g hg w hw
    exact ⟨l, hl, fun y => hp _ _ (hlf y)⟩

/-- **A monoidal functor to `K` lifts to `S` exactly when the class of the cocycle pulls back to
zero.** -/
theorem exists_lift_iff_map_eq_zero
    (X : ∀ {n : ℕ}, FourthInvariant.Simplex K (Fin n) → PreSimplex S (Fin n))
    (hX : ∀ {n m : ℕ} (b : FourthInvariant.Simplex K (Fin n)) (f : Fin m →o Fin n),
      X (b.pullback f) = (X b).pullback f)
    (hc : ∀ {n : ℕ} (b : FourthInvariant.Simplex K (Fin n)) {i j l : Fin n} (p : i ≤ j)
      (q : j ≤ l), S.IsComposite ((X b).triangle p q))
    (p : ∀ {n : ℕ}, S.Simplex (Fin n) → FourthInvariant.Simplex K (Fin n))
    (hp : ∀ {n : ℕ} (b : FourthInvariant.Simplex K (Fin n)) (y : S.Simplex (Fin n)),
      y.toFrame = (X b).toSimplexFrame → p y = b)
    {u : S.Simplex (Fin 4) → A} (φ : Additive kˣ ≃+ A)
    (hu : ∀ x y z, y.toPre = x.toPre.rescale (topUnit z) → u y = u x + φ (.ofMul z))
    {c : (coboundary K A 4).ker}
    (hd : ∀ y : S.Simplex (Fin 5), ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • u (y.face i) = c.1 (p y))
    {K' : Type u₂} [Category.{v₂} K'] [MonoidalCategory K'] [IsCategoricalGroup K']
    (F : MonoidalFunctor K' K) :
    (∃ l : ∀ {n : ℕ}, FourthInvariant.Simplex K' (Fin (n + 1)) → S.Simplex (Fin (n + 1)),
      (∀ {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (y : FourthInvariant.Simplex K' (Fin (n + 1))),
        l (y.pullback f) = (l y).pullback S f) ∧
      ∀ {n : ℕ} (y : FourthInvariant.Simplex K' (Fin (n + 1))),
        p (l y) = FourthInvariant.Simplex.map F y) ↔
    classifyingCohomology.map F A 4 (classifyingCohomology.mk c) = 0 := by
  have h := exists_lift_iff X hX hc p hp φ hu hd (Y := classifyingSSet K')
    (fun y => FourthInvariant.Simplex.map F y) fun _ _ => rfl
  refine Iff.trans ⟨?_, ?_⟩ (h.trans ⟨?_, ?_⟩)
  · rintro ⟨l, hl, hlp⟩
    exact ⟨fun {n} y => l (n := n.len) y, fun f y => hl _ y, fun y => hlp y⟩
  · rintro ⟨l, hl, hlp⟩
    exact ⟨fun {n} y => l (n := ⦋n⦌) y, fun {m n} f y => hl (m := ⦋m⦌) (n := ⦋n⦌)
      (SimplexCategory.Hom.mk f) y, fun {n} y => hlp (n := ⦋n⦌) y⟩
  · rintro ⟨w, hw⟩
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 ⟨w, funext hw⟩)
  · intro h₀
    obtain ⟨w, hw⟩ := AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 h₀)
    exact ⟨w, congrFun hw⟩

end TensorCat.BimodClass

end
