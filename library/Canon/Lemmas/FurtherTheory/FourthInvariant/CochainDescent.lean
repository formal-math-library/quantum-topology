/-
Cochains of the nerve of a 2-group that descend to its categorical group.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.SimplexCocycle
import Canon.Lemmas.TensorCat.Picard.Nerve.SphereTwist

/-!
# Cochains that descend

Let `S` be a 2-group of bimodule categories and `K` a categorical group. Over the simplices of the
nerve of `K` let there be objects and products of `S` with associativity isomorphisms.

* `TensorCat.BimodClass.PreSimplex.normal`: the associativity isomorphisms rescaled so that the
  pentagons with a repeated vertex hold, compatibly with faces.
* `TensorCat.BimodClass.PreSimplex.exists_face_eq_rescale`: over a 4-simplex they bound when one
  face is multiplied by the phase of the pentagon.
* `TensorCat.BimodClass.exists_defect_eq`: the phases of the pentagons compared with the coboundary
  of a function of the 3-simplices of `S` that grows with the associativity isomorphism.
* `TensorCat.BimodClass.exists_coboundary_eq`: a function of the 3-simplices of `S` that phases do
  not change, with coboundary from `K`, makes that coboundary one over `K`.
* `TensorCat.BimodClass.classifyingCohomology_mk_eq_mk`: two cocycles over `K` that become
  coboundaries of functions that phases change alike have the same class.
-/

noncomputable section

namespace TensorCat.BimodClass

open CategoryTheory MonoidalCategory FinBimodCat

open FurtherTheory.FourthInvariant (Cochain coboundary classifyingCohomology classifyingSSet)

open Simplex (topUnit)

universe w t v₁ u₁ s

variable {k : Type w} [Field k] [IsAlgClosed k] {C : FinTensorCat.{w, w, w + 1} k}
  [Simple (𝟙_ C.carrier)] {S : BimodClass.{w, w, w + 1, t} k C}

namespace PreSimplex

section Normal

variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ] (x : PreSimplex S ι)

/-- The normalising scalars are natural in injective maps of vertices. -/
theorem normaliser_pullback {f : κ →o ι} (hf : StrictMono f) {a b c d : κ} (p : a ≤ b) (q : b ≤ c)
    (r : c ≤ d) : (x.pullback f).normaliser a b c d = x.normaliser (f a) (f b) (f c) (f d) := by
  unfold normaliser
  simp only [hf.injective.eq_iff, hf.lt_iff_lt]
  rw [x.defect_pullback f (le_refl a) (le_refl a) (p.trans q) r,
    x.defect_pullback f p (le_refl b) (le_refl b) (q.trans r),
    x.defect_pullback f p q (le_refl c) (le_refl c)]

/-- The data rescaled so that the pentagons with a repeated vertex hold. -/
def normal : PreSimplex S ι :=
  (x.rescale fun i _ _ _ => x.defect i i i i i).normalise

/-- The pentagons with a repeated vertex hold. -/
theorem defect_normal {i j l m n : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n)
    (h : i = j ∨ j = l ∨ l = m ∨ m = n) : x.normal.defect i j l m n = 1 :=
  defect_normalise_of_eq _ (fun a => by
    rw [x.defect_rescale _ le_rfl le_rfl le_rfl le_rfl]
    simp) p q r s h

/-- The rescaled data are natural in injective maps of vertices. -/
theorem normal_pullback {f : κ →o ι} (hf : StrictMono f) :
    x.normal.pullback f = (x.pullback f).normal := by
  have e : (x.pullback f).rescale (fun i _ _ _ => (x.pullback f).defect i i i i i) =
      (x.rescale fun i _ _ _ => x.defect i i i i i).pullback f :=
    PreSimplex.ext' rfl fun {i j l m} p q r => heq_of_eq (congrArg (AssocIso.smul · _)
      (x.defect_pullback f (le_refl i) (le_refl i) (le_refl i) (le_refl i)))
  unfold normal
  rw [e]
  exact PreSimplex.ext' rfl fun {i j l m} p q r => heq_of_eq
    (congrArg (AssocIso.smul · _) (normaliser_pullback _ hf p q r).symm)

end Normal

/-- On four vertices the rescaled data are a simplex. -/
def normalSimplex (x : PreSimplex S (Fin 4))
    (hx : ∀ {i j l : Fin 4} (p : i ≤ j) (q : j ≤ l), S.IsComposite (x.triangle p q)) :
    S.Simplex (Fin 4) :=
  x.normal.toSimplex hx fun {i j l m n} p q r u => x.defect_normal p q r u (by omega)

/-- The pentagon on the five vertices of the rescaled data. -/
theorem defect_normal_top (x : PreSimplex S (Fin 5)) :
    x.normal.defect 0 1 2 3 4 * x.defect 1 1 1 1 1 = x.defect 0 1 2 3 4 := by
  rw [normal, defect_normalise_of_lt _ (by decide) (by decide) (by decide) (by decide),
    x.defect_rescale _ (by decide) (by decide) (by decide) (by decide)]
  simp [mul_assoc]

/-- **Over a 4-simplex the rescaled data bound** when one face is multiplied by the phase of the
pentagon. -/
theorem exists_face_eq_rescale (x : PreSimplex S (Fin 5))
    (hx : ∀ {i j l : Fin 5} (p : i ≤ j) (q : j ≤ l), S.IsComposite (x.triangle p q)) :
    ∃ y : S.Simplex (Fin 5), y.toFrame = x.toSimplexFrame ∧ ∀ i,
      (y.face i).toPre = ((x.pullback (SimplexCategory.δ i).toOrderHom).normalSimplex
        fun _ _ => hx _ _).toPre.rescale
          (topUnit (if i = 4 then x.normal.defect 0 1 2 3 4 else 1)) := by
  let N := x.normal
  let D := N.defect 0 1 2 3 4
  let β (i j l m : Fin 5) : kˣ := if i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3 then D else 1
  have hN : ∀ {i j l m n : Fin 5}, i ≤ j → j ≤ l → l ≤ m → m ≤ n →
      (N.rescale β).defect i j l m n = 1 := fun {i j l m n} p q r u => by
    rw [N.defect_rescale β p q r u]
    by_cases h : i = j ∨ j = l ∨ l = m ∨ m = n
    · rw [x.defect_normal p q r u h, one_mul]
      have h₁ {a b c : Fin 5} : β a a b c = 1 := if_neg (by omega)
      have h₂ {a b c : Fin 5} : β a b b c = 1 := if_neg (by omega)
      have h₃ {a b c : Fin 5} : β a b c c = 1 := if_neg (by omega)
      rcases h with rfl | rfl | rfl | rfl <;> simp [h₁, h₂, h₃]
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3 ∧ n = 4 := by omega
      simp [β, D]
  refine ⟨(N.rescale β).toSimplex hx hN, rfl, fun i => ?_⟩
  change (N.rescale β).pullback _ = ((x.pullback _).normal).rescale _
  rw [← x.normal_pullback (f := (SimplexCategory.δ i).toOrderHom) (Fin.strictMono_succAbove i)]
  refine PreSimplex.ext' rfl fun {a b c d} p q r => heq_of_eq (congrArg (AssocIso.smul · _) ?_)
  change (if i.succAbove a = 0 ∧ i.succAbove b = 1 ∧ i.succAbove c = 2 ∧ i.succAbove d = 3 then D
    else 1) = if a < b ∧ b < c ∧ c < d then (if i = 4 then D else 1) else 1
  have h : (i.succAbove a = 0 ∧ i.succAbove b = 1 ∧ i.succAbove c = 2 ∧ i.succAbove d = 3) ↔
      (a < b ∧ b < c ∧ c < d) ∧ i = 4 := by
    clear * -
    revert i a b c d
    decide
  simp only [h, ite_and]

end PreSimplex

variable {K : Type u₁} [Category.{v₁} K] [MonoidalCategory K] [IsCategoricalGroup K] {A : Type s}
  [AddCommGroup A]

open FurtherTheory

/-- **The phases of the pentagons and a cochain.** Let there be data of `S` over the simplices of
`K`. If a function `u` of 3-simplices grows by `φ z` when the associativity isomorphism is
multiplied by `z`, and over each 4-simplex its coboundary is `c`, then the phases of the pentagons
have the images `c` under `φ`, up to a coboundary over `K`. -/
theorem exists_defect_eq
    (X : ∀ {n : ℕ}, FourthInvariant.Simplex K (Fin n) → PreSimplex S (Fin n))
    (hX : ∀ {n m : ℕ} (b : FourthInvariant.Simplex K (Fin n)) (f : Fin m →o Fin n),
      X (b.pullback f) = (X b).pullback f)
    (hc : ∀ {n : ℕ} (b : FourthInvariant.Simplex K (Fin n)) {i j l : Fin n} (p : i ≤ j)
      (q : j ≤ l), S.IsComposite ((X b).triangle p q))
    {u : S.Simplex (Fin 4) → A} (φ : Additive kˣ →+ A)
    (hu : ∀ x y z, y.toPre = x.toPre.rescale (topUnit z) → u y = u x + φ (.ofMul z))
    {c : Cochain K A 4}
    (hd : ∀ (b : FourthInvariant.Simplex K (Fin 5)) (y : S.Simplex (Fin 5)),
      y.toFrame = (X b).toSimplexFrame → ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • u (y.face i) = c b) :
    ∃ s, ∀ b, φ (.ofMul ((X b).defect 0 1 2 3 4)) = c b - coboundary K A 3 s b := by
  let s (b : FourthInvariant.Simplex K (Fin 4)) : A := u ((X b).normalSimplex (hc b))
  let d (b : FourthInvariant.Simplex K (Fin 4)) : A := φ (.ofMul ((X b).defect 0 0 0 0 0))
  refine ⟨s - d, fun b => ?_⟩
  obtain ⟨y, hy, hz⟩ := (X b).exists_face_eq_rescale (hc b)
  have hs (i : Fin 5) : u (y.face i) = s ((classifyingSSet K).δ i b) +
      φ (.ofMul (if i = 4 then (X b).normal.defect 0 1 2 3 4 else 1)) := by
    rw [hu _ _ _ (hz i)]
    congr 1
    change u (PreSimplex.normalSimplex _ _) = u (PreSimplex.normalSimplex (X (b.pullback _)) _)
    congr 2
    exact (hX _ _).symm
  have hd' (i : Fin 5) : d ((classifyingSSet K).δ i b) =
      φ (.ofMul ((X b).defect (i.succAbove 0) (i.succAbove 0) (i.succAbove 0) (i.succAbove 0)
        (i.succAbove 0))) := by
    change φ (.ofMul ((X (b.pullback _)).defect 0 0 0 0 0)) = _
    rw [hX, PreSimplex.defect_pullback _ _ le_rfl le_rfl le_rfl le_rfl]
    rfl
  have hδ : coboundary K A 3 (s - d) b =
      ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • (s ((classifyingSSet K).δ i b) -
        d ((classifyingSSet K).δ i b)) := rfl
  rw [hδ, ← hd b y hy, ← (X b).defect_normal_top, ofMul_mul, map_add]
  simp only [hs, hd']
  rw [← Finset.sum_sub_distrib]
  simp [Fin.sum_univ_five, Fin.succAbove]
  abel

/-- **A cochain descends.** Let there be data of `S` over the simplices of `K`. If phases do not
change a function `v` of 3-simplices, and over each 4-simplex its coboundary is `d`, then `d` is a
coboundary over `K`. -/
theorem exists_coboundary_eq
    (X : ∀ {n : ℕ}, FourthInvariant.Simplex K (Fin n) → PreSimplex S (Fin n))
    (hX : ∀ {n m : ℕ} (b : FourthInvariant.Simplex K (Fin n)) (f : Fin m →o Fin n),
      X (b.pullback f) = (X b).pullback f)
    (hc : ∀ {n : ℕ} (b : FourthInvariant.Simplex K (Fin n)) {i j l : Fin n} (p : i ≤ j)
      (q : j ≤ l), S.IsComposite ((X b).triangle p q))
    {v : S.Simplex (Fin 4) → A}
    (hv : ∀ x y z, y.toPre = x.toPre.rescale (topUnit z) → v y = v x) {d : Cochain K A 4}
    (hd : ∀ (b : FourthInvariant.Simplex K (Fin 5)) (y : S.Simplex (Fin 5)),
      y.toFrame = (X b).toSimplexFrame → ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • v (y.face i) = d b) :
    ∃ w, coboundary K A 3 w = d := by
  obtain ⟨w, hw⟩ := exists_defect_eq X hX hc 0 (fun x y z h => by simp [hv x y z h]) hd
  exact ⟨w, funext fun b => (sub_eq_zero.1 (hw b).symm).symm⟩

/-- **Two cocycles have the same class** when over the nerve of `S` they become the coboundaries of
functions that phases change alike. Here `p` is a projection to `K` that has sections on the
products: objects `M`, products `t` and associativity isomorphisms. -/
theorem classifyingCohomology_mk_eq_mk {M : K → S.Obj}
    {t : ∀ {F F' F'' : K}, (F ⊗ F' ⟶ F'') →
      Composite (S.toBimod (M F)) (S.toBimod (M F')) (S.toBimod (M F''))}
    (ht : ∀ {F F' F'' : K} (e : F ⊗ F' ⟶ F''), S.IsComposite (t e))
    (ha : ∀ {F G H FG GH X : K} (p : F ⊗ G ⟶ FG) (q : G ⊗ H ⟶ GH) (p' : FG ⊗ H ⟶ X)
      (q' : F ⊗ GH ⟶ X), p ▷ H ≫ p' = (α_ F G H).hom ≫ F ◁ q ≫ q' →
        Nonempty (AssocIso (t p) (t p') (t q) (t q')))
    {p : S.Simplex (Fin 5) → FourthInvariant.Simplex K (Fin 5)}
    (hp : ∀ (b : FourthInvariant.Simplex K (Fin 5)) (y : S.Simplex (Fin 5)),
      y.toFrame = ⟨fun i j h => M (b.edge i j h), fun h h' => t (b.triangle h h')⟩ → p y = b)
    {u u' : S.Simplex (Fin 4) → A}
    (hu : ∀ x y z, y.toPre = x.toPre.rescale (topUnit z) → u y - u x = u' y - u' x)
    {c c' : (coboundary K A 4).ker}
    (hc : ∀ y : S.Simplex (Fin 5), ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • u (y.face i) = c.1 (p y))
    (hc' : ∀ y : S.Simplex (Fin 5), ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • u' (y.face i) = c'.1 (p y)) :
    classifyingCohomology.mk c = classifyingCohomology.mk c' := by
  refine Eq.symm (QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_))
  obtain ⟨w, hw⟩ := exists_coboundary_eq (S := S) (v := u - u') (d := c.1 - c'.1)
    (fun b => ⟨⟨fun i j h => M (b.edge i j h), fun h h' => t (b.triangle h h')⟩,
      fun h h' h'' => (ha _ _ _ _ (b.triangle_assoc h h' h'')).some⟩)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ => ht _)
    (fun x y z h => sub_eq_sub_iff_sub_eq_sub.1 (hu x y z h)) fun b y hy => by
      simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, hc, hc', hp b y hy]
      rfl
  exact ⟨w, hw.trans (by simp [sub_eq_neg_add])⟩

end TensorCat.BimodClass

end
